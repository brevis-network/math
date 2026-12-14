"""Compare Lean exports of the standalone statement and the final proof.

Use with lean4export v4.33.0 compiled by Lean 4.33.1. This program
checks the statement prefix, names, final type, safety and axiom
inventory. Run the external kernels separately for type checking.
"""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

STANDARD = {("propext",), ("Classical","choice"), ("Quot","sound")}
NAMESPACES = ("BinaryDLP", "BitDLP", "SingleDLP")


def require(p, message):
    if not p:
        raise ValueError(message)


def unique_object(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), "duplicate JSON key")
    return d


def compare(statement, proof, namespace="BinaryDLP"):
    require(namespace in NAMESPACES, "unknown statement")
    subject = (namespace, "PolynomialTime")
    result = (namespace, "polynomial_time")
    names = [()]
    names_seen = set()
    declared = set()
    constants = {}
    axioms = set()
    counts = Counter()
    counts0 = None
    idx = 0
    prop_idx = None
    digest = hashlib.sha256()
    spec_digest = hashlib.sha256()
    prefix = True
    last = None
    with statement.open("rb") as spec, proof.open("rb") as stream:
        for line, raw in enumerate(stream,1):
            digest.update(raw)
            if prefix:
                expected = spec.readline()
                if not expected:
                    require(last is not None and last[0] == "def" and
                            names[last[1]["name"]] == subject and
                            last[1]["levelParams"] == [] and
                            prop_idx is not None and last[1]["type"] == prop_idx, "wrong standalone statement")
                    counts0 = counts.copy()
                    prefix = False
                else:
                    require(raw == expected, f"statement mismatch at record {line}")
                    spec_digest.update(raw)
            item = json.loads(raw, object_pairs_hook=unique_object)
            last = None
            if line == 1:
                meta = item["meta"]
                require(meta["format"]["version"] == "3.1.0", "unexpected format")
                print("Lean",meta["lean"]["version"],"export",meta["format"]["version"])
            elif "in" in item:
                i = item["in"]
                require(i == len(names), "nonconsecutive name index")
                if "str" in item:
                    key = item["str"]
                    leaf = key["str"]
                    require(type(leaf) is str,"malformed string component")
                else:
                    key = item["num"]
                    leaf = key["i"]
                    require(type(leaf) is int and leaf >= 0,"malformed natural component")
                parent = key["pre"]
                require(0 <= parent < i,"invalid name prefix")
                name = names[parent]+(leaf,)
                require(name not in names_seen,"duplicate name")
                names_seen.add(name)
                names.append(name)
            elif "ie" in item:
                require(item["ie"] == idx and len(item) == 2,
                        "malformed or nonconsecutive expression entry")
                if "const" in item:
                    constants[idx] = item["const"]
                elif item.get("sort") == 0:
                    prop_idx = idx
                idx += 1
            elif "il" in item:
                pass
            else:
                require(len(item) == 1, "expected declaration")
                kind, value = next(iter(item.items()))
                if kind == "inductive":
                    items = [(key, r) for key in ("types","ctors","recs") for r in value[key]]
                else:
                    require(kind in ("thm","def","opaque","quot","axiom"),"unexpected kind")
                    items = [(kind,value)]
                for k, r in items:
                    i = r["name"]
                    require(0 < i < len(names) and i not in declared,"invalid declaration name")
                    require(not r.get("isUnsafe",False) and
                            r.get("safety","safe") == "safe", "unsafe or partial declaration")
                    declared.add(i)
                    counts[k] += 1
                    if k == "axiom":
                        axioms.add(names[i])
                last = kind, value
        require(not prefix and counts0 is not None, "missing proof suffix")
        require(last is not None and last[0] == "thm","no final theorem")
        thm = last[1]
        require(names[thm["name"]] == result and thm["levelParams"] == [],"wrong theorem")
        type_expr = constants[thm["type"]]
        require(names[type_expr["name"]] == subject and type_expr["us"] == [],
                "final type must be precisely the standalone constant")
        require(axioms == STANDARD, "unexpected axiom set")
    print("Standalone SHA256",spec_digest.hexdigest())
    print("Proof SHA256",digest.hexdigest())
    print("The entire standalone export is a byte-identical prefix.")
    print("Standalone and total declarations",sum(counts0.values()),sum(counts.values()))
    print("Total declaration counts",dict(sorted(counts.items())))
    print("Axioms",", ".join(".".join(x) for x in sorted(axioms)))
    print(f"Final theorem {namespace}.polynomial_time : {namespace}.PolynomialTime")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("statement",type=Path)
    p.add_argument("proof",type=Path)
    p.add_argument("--namespace", choices=NAMESPACES, default="BinaryDLP")
    args = p.parse_args()
    compare(args.statement,args.proof,args.namespace)
