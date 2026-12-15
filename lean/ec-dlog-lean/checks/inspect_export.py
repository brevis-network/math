"""Bind the two named theorems to the independent statement prefix.

The external kernel is responsible for type checking. This pass compares
the octets of the specification, records declaration counts, and rejects
unexpected axioms and mismatched statement indices.
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path


def require(test, why):
    if not test:
        raise ValueError(why)


def unique(pairs):
    data = dict(pairs)
    require(len(data) == len(pairs), "duplicate object key")
    return data


def compare_prefix(expected, proof):
    spec = hashlib.sha256()
    length = 0
    with expected.open('rb') as src, proof.open('rb') as dst:
        for block in iter(lambda: src.read(2**20), b''):
            require(block == dst.read(len(block)), 'mismatch in expected prefix')
            spec.update(block)
            length += len(block)
    print('Exact prefix', length, 'bytes', spec.hexdigest())
    return length


def inspect(expected, proof, linked):
    limit = compare_prefix(expected, proof)
    targets = [('ECSolve', 'elliptic_discrete_logarithm'), ('ECSolve', 'single_tape')]
    statements = [('ECSolve', 'Expected', 'search'), ('ECSolve', 'Expected', 'single')]
    links = [('ECSolve', 'Links', 'search'), ('ECSolve', 'Links', 'single')]
    linked_names = set(statements + targets)
    root = ('ECSolve', 'Specification', 'SearchAt')
    allowed = {('propext',), ('Classical', 'choice'), ('Quot', 'sound')}
    names, seen = [()], set()
    declarations, axioms = set(), set()
    hits = {}
    constants = {}
    expr, level, size = 0, 1, 0
    counts = collections.Counter()
    digest = hashlib.sha256()
    prop = None
    last = None
    kinds = ('thm', 'def', 'quot', 'opaque', 'axiom')
    prefix_checked = False
    with proof.open('rb') as src:
        for line, raw in enumerate(src, 1):
            size += len(raw)
            digest.update(raw)
            item = json.loads(raw, object_pairs_hook=unique)
            last = None
            if line == 1:
                meta = item['meta']
                require(meta['format']['version'] == '3.1.0', 'unexpected format')
                require(meta['lean']['version'] == '4.30.0-rc2', 'unexpected Lean')
                require(meta['lean']['githash'] == '3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc',
                        'unexpected Lean revision')
                print('Metadata', meta)
            elif 'ie' in item:
                require(item['ie'] == expr and len(item) == 2, 'expression numbering')
                if 'const' in item:
                    constant = item['const']
                    name = names[constant['name']]
                    if name in linked_names and constant['us'] == []:
                        constants[expr] = name
                if item.get('sort') == 0:
                    require(prop is None, 'duplicate sort 0')
                    prop = expr
                expr += 1
            elif 'il' in item:
                require(item['il'] == level and len(item) == 2, 'level numbering')
                level += 1
            elif 'in' in item:
                idx = item['in']
                require(idx == len(names) and len(item) == 2, 'name numbering')
                if 'str' in item:
                    value = item['str']
                    component = value['str']
                    require(type(component) is str, 'name string')
                else:
                    value = item['num']
                    component = value['i']
                    require(type(component) is int and component >= 0, 'name index')
                parent = value['pre']
                require(0 <= parent < idx and (parent,component) not in seen, 'name tree')
                seen.add((parent,component))
                names.append(names[parent]+(component,))
            else:
                require(len(item) == 1, 'declaration record')
                kind, details = next(iter(item.items()))
                if kind == 'inductive':
                    block = ((key, d) for key in ('types','ctors','recs') for d in details[key])
                else:
                    require(kind in kinds, 'unknown declaration form')
                    block = [(kind, details)]
                for tag, decl in block:
                    idx = decl['name']
                    require(0 < idx < len(names) and idx not in declarations, 'declaration index')
                    require(not decl.get('isUnsafe',False) and decl.get('safety','safe') == 'safe',
                            'unsafe or partial declaration')
                    declarations.add(idx)
                    name = names[idx]
                    require(0 <= decl['type'] < expr, 'type index')
                    if 'value' in decl:
                        require(0 <= decl['value'] < expr, 'value index')
                    if tag == 'axiom':
                        axioms.add(name)
                    if name in (root, *targets, *statements, *links):
                        require(decl['levelParams'] == [], 'unexpected universe parameters')
                        require(tag == ('thm' if name in targets or name in links else 'def'), 'wrong kind')
                        require(decl['all'] == [idx], 'unexpected mutual declaration')
                        hits[name] = (size, decl['type'], decl['value'])
                        print('Declaration', '.'.join(name), 'type', decl['type'], 'value', decl['value'])
                    counts[tag] += 1
                    last = name
            if size == limit:
                require(last == (statements[-1] if linked else root), 'last prefix declaration')
                print('Prefix declarations', len(declarations))
                prefix_checked = True
    require(prefix_checked, 'missing exact prefix')
    require(last == (links[-1] if linked else targets[-1]), 'unexpected proof endpoint')
    require(axioms == allowed, 'unexpected axiom inventory')
    require(root in hits and all(t in hits and hits[t][0] > limit for t in targets), 'missing targets')
    require(hits[targets[0]][0] < hits[targets[1]][0], 'wrong theorem order')
    if linked:
        for typ, theorem, link in zip(statements, targets, links):
            pos, universes, expr_id = hits[typ]
            require(pos <= limit and universes == prop, 'expected a proposition')
            require(link in hits, 'missing binding')
            end, target_expr, proof_expr = hits[link]
            require(end > hits[theorem][0], 'binding precedes proof')
            require(constants.get(target_expr) == typ, 'binding is not the expected proposition')
            require(constants.get(proof_expr) == theorem, 'binding is not the original theorem')
            print('Direct binding', '.'.join(link), '.'.join(typ), '.'.join(theorem))
            if expr_id == hits[theorem][1]:
                print('Identical expression index', expr_id, '.'.join(typ), '.'.join(theorem))
    print('Declarations', len(declarations), dict(counts))
    print('Axioms', ', '.join(sorted('.'.join(x) for x in axioms)))
    print('Expressions', expr, 'levels', level-1, 'names', len(names)-1)
    print('Proof', size, 'bytes', digest.hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('expected', type=Path)
    parser.add_argument('proof', type=Path)
    parser.add_argument('--linked', action='store_true')
    options = parser.parse_args()
    inspect(options.expected, options.proof, options.linked)
