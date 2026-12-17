#!/usr/bin/env bash
set -euo pipefail

# Build and verify the complete single-tape TM0 Lean 4 formalization of Theorem 1.2
# (`Sqrt12.Theorem12.{theorem_1_2_order_and_search, theorem_1_2_search, theorem_1_2_all_fields}`).
#
# Usage:
#   ./build_sqrt12.sh <MATHLIB_PACKAGES_DIR> <V1_OBJECTS_DIR> <OUT_OBJECTS_DIR> [JOBS]
#
# Example:
#   ./build_sqrt12.sh /path/to/.lake/packages /path/to/v1-objects /path/to/sqrt12-objects 4

if [ "$#" -lt 3 ]; then
  echo "Usage: $0 <MATHLIB_PACKAGES_DIR> <V1_OBJECTS_DIR> <OUT_OBJECTS_DIR> [JOBS]" >&2
  exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PACKAGES="$1"
V1="$2"
OUT="$3"
JOBS="${4:-2}"

LIBS="$OUT:$V1"
for d in "$PACKAGES"/*/.lake/build/lib/lean; do
  LIBS="$LIBS:$d"
done
export LEAN_PATH="$LIBS"

build_one() {
  local src="$1"
  local mod="$2"
  local rel="${mod//.//}"
  local target="$OUT/$rel.olean"
  if [ -f "$target" ]; then
    return 0
  fi
  mkdir -p "$(dirname "$target")"
  echo "[build] $mod"
  lean -j "$JOBS" -DwarningAsError=true -o "$target" "$src"
}

cd "$SCRIPT_DIR"

# 1. Prerequisite modules already in this repository
build_one "../ec-dlog/formal/ECIdentity/Shell.lean" "ECIdentity.Shell"
build_one "LocalTape.lean" "LocalTape"
build_one "RateSqrtTwelve.lean" "RateSqrtTwelve"
build_one "AgainstV1.lean" "AgainstV1"

# 2. All 85 Sqrt12 modules in verified topological order
python3 - <<'PY' | while read -r mod; do
import glob, re, os
from collections import defaultdict, deque

mods = {}
for p in sorted(glob.glob("Sqrt12/*.lean")):
    name = "Sqrt12." + os.path.basename(p)[:-5]
    imps = re.findall(r"^import\s+(Sqrt12\.[A-Za-z0-9_]+)", open(p).read(), re.M)
    mods[name] = imps

indeg = {m: 0 for m in mods}
rev = defaultdict(list)
for m, imps in mods.items():
    for dep in imps:
        indeg[m] += 1
        rev[dep].append(m)

q = deque(sorted([m for m, d in indeg.items() if d == 0]))
while q:
    u = q.popleft()
    print(u)
    for v in sorted(rev[u]):
        indeg[v] -= 1
        if indeg[v] == 0:
            q.append(v)
PY
  rel="${mod//.//}"
  build_one "${rel}.lean" "$mod"
done

echo "[verify] Running leanchecker --verbose --fresh Sqrt12.Theorem12"
leanchecker --verbose --fresh Sqrt12.Theorem12
echo "[ok] Theorem 1.2 verified cleanly!"
