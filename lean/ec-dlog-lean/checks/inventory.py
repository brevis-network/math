"""Record source files for the verification-module import graph."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

project = Path(sys.argv[1]).resolve()
objects = Path(sys.argv[2]).resolve()
packages = Path(sys.argv[3]).resolve()
out = Path('logs')
pattern = re.compile(r'(?m)^(?:(?:public|private|meta) +)*import +([\w.]+)')
ignored = {'Lean', 'Mathlib', 'Init', 'Std', 'Lake'}


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(2 ** 20), b''):
            h.update(block)
    return h.hexdigest()


def source(n):
    root = n.split('.')[0]
    path = Path(*n.split('.')).with_suffix('.lean')
    if root == 'ECIdentity':
        return project / 'formal' / path
    if root in {'ECSolve', 'DLog'}:
        return project / 'certified' / path
    return project / 'certified' / 'auxiliary' / path


def closure(toplevel):
    graph = {}
    def visit(module):
        if module in graph:
            return
        deps = pattern.findall(source(module).read_text(encoding='utf-8'))
        graph[module] = [name for name in deps if name.split('.')[0] not in ignored]
        for name in graph[module]:
            visit(name)
    visit(toplevel)
    return graph


spec = closure('ECSolve.Specification')
full = closure('ECSolve.Verification')
if not spec.keys() <= full.keys():
    raise ValueError('The verification module does not contain the specification.')
if 'ECSolve.Verification' in spec:
    raise ValueError('The specification depends on the result.')
print('Specification local modules', len(spec))
print('Verification local modules', len(full))
(out/'local-imports.json').write_text(json.dumps(full, sort_keys=True, indent=2) + '\n')
with (out/'local-sources.sha256').open('w') as src:
    for n in sorted(full):
        path = source(n)
        print(sha(path), path.relative_to(project), sep='  ', file=src)
    for path in (project/'certified'/'lean-toolchain', project/'certified'/'lakefile.toml'):
        print(sha(path), path.relative_to(project), sep='  ', file=src)
with (out/'local-objects.sha256').open('w') as obj:
    for n in sorted(full):
        path = objects/Path(*n.split('.')).with_suffix('.olean')
        print(sha(path), path.relative_to(objects), sep='  ', file=obj)
with (out/'packages.txt').open('w') as pkg:
    for folder in sorted(packages.iterdir()):
        if (folder/'.git').exists():
            rev = subprocess.check_output(['git', '-C', str(folder), 'rev-parse', 'HEAD'], text=True)
            print(folder.name, rev.strip(), file=pkg)
manifest = packages / 'mathlib' / 'lake-manifest.json'
print('Package manifest', sha(manifest))
print('Local sources', sha(out/'local-sources.sha256'))
print('Local objects', sha(out/'local-objects.sha256'))
