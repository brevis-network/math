#!/usr/bin/env bash
# Optionally provide the parent of an already built mathlib and its sibling
# dependencies as argument one. Without it use the local Lake environment.
set -euo pipefail
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
mkdir -p "$temp/ECIdentity"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ "$#" == 1 ]]; then
    packages=$(realpath "$1")
    expected=$(sed -n 's/^rev = "\(.*\)"$/\1/p' lakefile.toml)
    [[ $(git -C "$packages/mathlib" rev-parse HEAD) == "$expected" ]]
    paths=$(printf '%s:' "$packages"/*/.lake/build/lib/lean)
else
    paths="$(lake env printenv LEAN_PATH):"
fi
export LEAN_PATH="$temp:$paths"
lean --version
mapfile -t files < <(python3 - <<'PY'
from graphlib import TopologicalSorter
from pathlib import Path
import re
files = sorted(Path('ECIdentity').glob('*.lean')) + [Path('ECIdentity.lean')]
graph = TopologicalSorter()
for file in files:
    parents = re.findall(r'^import (ECIdentity\.\w+)\s*$', file.read_text(), re.M)
    graph.add(file, *(Path(p.replace('.', '/')+'.lean') for p in parents))
for file in graph.static_order():
    print(file)
PY
)
for file in "${files[@]}"; do
    echo "Checking $file"
    lean -DwarningAsError=true -o "$temp/${file%.lean}.olean" "$file" | tee -a "$temp/audit.log"
done
echo "Checking all declarations through Audit.lean"
lean -DwarningAsError=true Audit.lean | tee -a "$temp/audit.log"
python3 - "$temp/audit.log" <<'PY'
import pathlib
import re
import sys
files = list(pathlib.Path('ECIdentity').glob('*.lean')) + [pathlib.Path('ECIdentity.lean')]
wanted = sum(len(re.findall(r'(?m)^#print axioms ', f.read_text())) for f in files)
log = pathlib.Path(sys.argv[1]).read_text()
found = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
empty = log.count('does not depend on any axioms')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
audited_modules = set(re.findall(r'(?m)^Module audit (ECIdentity\.\w+) ', log))
expected_modules = {'ECIdentity.' + f.stem for f in files if f.parent != pathlib.Path('.')}
if audited_modules != expected_modules:
    raise SystemExit(f'Missing or unexpected modules: {audited_modules ^ expected_modules}')
for ax in found:
    others = {x.strip() for x in ax.split(',') if x.strip()} - allowed
    if others:
        raise SystemExit('Extra axioms: ' + str(others))
if not wanted or len(found)+empty != wanted:
    raise SystemExit(f'Mismatched number of axiom statements: {len(found)+empty}/{wanted}')
print(f'PASS: {wanted} audited axiom reports, no additional axioms')
PY
