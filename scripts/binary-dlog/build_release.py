#!/usr/bin/env python3
"""Create the source archive and the optional bundle with proof exports.

Build the PDF first. Only the study's source and public verification files
are included. No compiled Lean objects, build caches, or scratch data.
"""
from __future__ import annotations

import argparse
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / 'paper'
OUTPUT = ROOT / 'output'
RELEASE = OUTPUT / 'source'
MAIN = 'binary-logarithms'
PREFIX = MAIN + '/'
PROOF = 'output/proof'
BIT_PROOF = 'output/bitproof'
SINGLE_PROOF = 'output/singleproof'
VARIANTS = {PROOF: '-complete', BIT_PROOF: '-bits', SINGLE_PROOF: '-single'}


def entries():
    include = {'README.md', 'README.en.md', 'GUIDE.zh.md', 'short-proof.md', 'CITATION.cff',
               'LICENSES/CC-BY-4.0.txt', 'LICENSES/MIT.txt', 'paper/hexagon-source.sha256',
               'build_release.py',
               'paper/build.py', 'paper/README.md', 'paper/build.sha256',
               'notes/verify_two_polynomial.cpp', 'notes/verify_two_polynomial_geometry.py',
               'research/faster_spectrum_lift.md', 'research/detshort.md',
               'research/adaptive.md', 'research/explicit_tm.md',
               'output/pdf/' + MAIN + '.pdf'}
    for folder in VARIANTS:
        include.update({folder + '/archives.sha256', folder + '/exports.sha256'})
    for name in ('formal', 'checks', 'reference', 'bare', 'oracle', 'extra', 'priced'):
        for src in (ROOT / name).rglob('*'):
            parts = src.relative_to(ROOT).parts
            if '.lake' in parts or '__pycache__' in parts:
                continue
            if (src.is_file() and not src.is_symlink() and src.suffix not in
                    ('.pyc', '.olean', '.ilean', '.o', '.obj', '.exe', '.partial')):
                include.add(src.relative_to(ROOT).as_posix())
    for dir_ in (PAPER, PAPER / 'bundles'):
        tex = dir_ / (MAIN+'.tex')
        for name in [MAIN] + re.findall(r'\\input\{([^{}]+)\}',tex.read_text(encoding='utf-8')):
            include.add((dir_ / (name+'.tex')).relative_to(ROOT).as_posix())
    for patt in ('README.md', 'binary*', 'check_*', 'decoder*', 'factor_certificates.py',
                 'field256.hpp', 'grid_hermite*.py', 'grid_hermite.cpp',
                 'grid_hermite*.json', 'hecke_hermite*.py', 'hecke_hermite*.json',
                 'hecke_hermite_decode.cpp', 'hecke_whittaker*.py',
                 'minitransfer*', 'modular_panel.py', 'pair*', 'panel*',
                 'transfer*', 'two_example*'):
        for src in (ROOT / 'tests').glob(patt):
            if src.suffix in ('.md', '.cpp', '.hpp', '.py', '.json'):
                include.add(src.relative_to(ROOT).as_posix())
    for src in (ROOT / 'tests/logs').glob('*.log'):
        include.add(src.relative_to(ROOT).as_posix())
    return include


def audit(names):
    for entry in sorted(names):
        source = ROOT / entry
        if not source.is_file() or source.is_symlink() or not source.resolve().is_relative_to(ROOT):
            raise ValueError(f'Unrecognized file {entry}')
        if entry.endswith('.md'):
            for ref in re.findall(r'\]\(([^)]+)\)', source.read_text(encoding='utf-8')):
                if ref.startswith(('https://', 'http://', '#')):
                    continue
                target = (source.parent / ref.split('#')[0]).resolve().relative_to(ROOT).as_posix()
                if target not in names and not any(n.startswith(target+'/') for n in names):
                    raise ValueError(f'Missing link in {entry} to {ref}')
    subprocess.run(['python3','-BS','formal/verify-logs.py'], cwd=ROOT, check=True)
    required = {'formal/BinaryPT/Solve.lean', 'formal/BinaryPT/PublicStatement.lean',
                'bare/BitDLPStatement.lean', 'bare/BitDLPSolve.lean',
                'extra/Pauli.lean', 'oracle/BlackSolve.lean', 'oracle/BlackFlags.lean',
                'extra/Stationary.lean', 'extra/DiagonalShift.lean', 'extra/deterministic.log',
                'extra/Adaptive.lean', 'extra/RankLoss.lean', 'extra/Resolvent.lean',
                'extra/Budget.lean', 'extra/README.md', 'tests/check_panels.py', 'tests/logs/check-panels.log',
                'paper/condense.tex', 'paper/projector.tex', 'extra/Condenser.lean',
                'tests/check_projector.py', 'tests/logs/check-projector.log',
                'tests/check_mixed.py', 'tests/check_condense.py',
                'tests/logs/check-mixed.log', 'tests/logs/check-condense.log',
                'checks/check_release.py', 'checks/rebuild_local.py', 'checks/replay_adaptive.py',
                'priced/kernel/PriceNumber.lean', 'priced/SingleStatement.lean',
                'priced/SingleSolve.lean', 'priced/logs/Audit.log', 'priced/logs/fresh.log',
                'priced/logs/replay.log', 'priced/logs/nanoda.log',
                'tests/check_budget.py', 'tests/check_blocks.py', 'tests/check_merges.py',
                'tests/check_diagonal.py', 'tests/check_dual.py', 'tests/check_singular.py',
                'reference/stationary.py', 'tests/check_stationary.py',
                'reference/adaptive.py', 'tests/check_adaptive.py', 'tests/logs/check-adaptive.log',
                'priced/logs/lean4lean.log', 'priced/logs/additional.log',
                'paper/parallel.tex', 'paper/mixed.tex', 'paper/adaptive.tex', 'paper/dual.tex',
                'paper/blocks.tex', 'paper/compact.tex', 'paper/budget.tex', 'paper/stationary.tex'}
    text = (PAPER / 'build.sha256').read_text(encoding='utf-8')
    pdf_sources = {n for n in names if n.startswith('paper/') and n.endswith('.tex') and n.count('/') == 1}
    pdf_sources.update({'paper/build.py', 'output/pdf/' + MAIN + '.pdf'})
    if {line.split('  ', 1)[1] for line in text.splitlines()} != pdf_sources:
        raise ValueError('Mismatch between the chapter list and PDF build. Rebuild the paper.')
    subprocess.run(['sha256sum', '--check', '--quiet', 'paper/build.sha256'], cwd=ROOT, check=True)
    # Bind the small TeX archive to exactly the chapters listed above, with no TeX installation needed.
    from paper.build import make_zip, source_files
    digest = sha256(make_zip(source_files())).hexdigest()
    if (PAPER / 'hexagon-source.sha256').read_text() != f'{digest}  hexagon-source.zip\n':
        raise ValueError('Stale submission source digest. Rebuild the paper.')
    if required - names:
        raise ValueError(f'Missing entry points {sorted(required - names)}')


def write_zip(entries, suffix):
    path = RELEASE / (MAIN + suffix + '.zip')
    staging = path.with_suffix('.partial')
    with ZipFile(staging,'w') as z:
        def add_one(name, data):
            info = ZipInfo(PREFIX + name, date_time=(2026,12,14,0,0,0))
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith('.sh') else 0o100644) << 16
            compressed = ZIP_STORED if name.endswith('.zst') else ZIP_DEFLATED
            z.writestr(info, data, compress_type=compressed, compresslevel=8)
        digests = []
        for name in sorted(entries):
            body = (ROOT / name).read_bytes()
            digests.append(f'{sha256(body).hexdigest()}  {name}\n')
            add_one(name,body)
        add_one('SHA256SUMS', ''.join(digests).encode())
    with ZipFile(staging) as z:
        if z.testzip() is not None:
            raise ValueError('CRC verification failed')
    staging.replace(path)
    print(path.name, path.stat().st_size, 'bytes', len(entries), 'files plus manifest')
    return path


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--with-proof', action='store_true',help='also write one archive per pair of proof exports')
    options = p.parse_args()
    RELEASE.mkdir(exist_ok=True,parents=True)
    items = entries()
    audit(items)
    if options.with_proof:
        for folder in VARIANTS:
            subprocess.run(['sha256sum','--check','archives.sha256'],cwd=ROOT / folder,check=True)
    paths = [write_zip(items, '-source')]
    if options.with_proof:
        for folder, suffix in VARIANTS.items():
            proof_set = {folder + '/' + base + '.ndjson.zst' for base in ('statement', 'solve')}
            paths.append(write_zip(items | proof_set, suffix))
    with (RELEASE / 'SHA256SUMS').open('w',encoding='ascii',newline='\n') as out:
        for path in paths:
            out.write(f'{sha256(path.read_bytes()).hexdigest()}  {path.name}\n')
    subprocess.run(['python3', '-BS', 'checks/check_release.py', '--compare-tree',
                    *map(str, paths)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
