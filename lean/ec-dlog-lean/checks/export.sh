#!/usr/bin/env bash
# Usage: bash export.sh PROJECT OBJECTS PACKAGES EXPORTER NEW_DIRECTORY [linked]
# PROJECT contains certified/ and formal/. OBJECTS contains ECSolve/Verification.olean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(realpath "$1")
objects=$(realpath "$2")
packages=$(realpath "$3")
exporter=$(realpath "$4")
mkdir -- "$5"
out=$(realpath "$5")
mode="${6:-raw}"
test -r "$objects/ECSolve/Verification.olean"
test -r "$objects/ECSolve/Specification.olean"
test -x "$exporter"
export LEAN_NUM_THREADS=1
export LEAN_SYSROOT="$(cd "$root/certified" && lean --print-prefix)"
ulimit -s 131072
export LEAN_PATH="$objects"
for lib in "$packages"/*/.lake/build/lib/lean; do
    if [[ -d "$lib" ]]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
cd "$out"
mkdir logs artifacts
"$LEAN_SYSROOT/bin/lean" --version | tee logs/lean-version.txt
grep -q '3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc' logs/lean-version.txt
sha256sum "$exporter" | sed 's#  .*/#  #' > logs/exporter.sha256
python3 -BS "$here/inventory.py" "$root" "$objects" "$packages" | tee logs/inventory.log
types=(ECSolve.Specification.SearchAt)
targets=(ECSolve.elliptic_discrete_logarithm ECSolve.single_tape)
statement=(ECSolve.Specification)
proof=(ECSolve.Verification)
flags=()
if [[ "$mode" == linked ]]; then
    cp -- "$here/Expected.lean" "$here/Links.lean" .
    export LEAN_PATH="$out:$LEAN_PATH"
    python3 -BS "$here/watch.py" spec-compile "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true \
        -o Expected.olean Expected.lean > logs/spec-compile.log 2>&1
    python3 -BS "$here/watch.py" links-compile "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o Links.olean Links.lean > logs/links-compile.log 2>&1
    types+=(ECSolve.Expected.search ECSolve.Expected.single)
    targets+=(ECSolve.Links.search ECSolve.Links.single)
    statement=(Expected)
    proof=(Links)
    flags=(--linked)
elif [[ "$mode" != raw ]]; then
    echo "Expected raw or linked" >&2
    exit 2
fi
python3 -BS "$here/watch.py" statement "$exporter" "${statement[@]}" -- "${types[@]}" \
    > artifacts/statement.ndjson 2> logs/statement.stderr
python3 -BS "$here/watch.py" solve "$exporter" "${proof[@]}" -- "${types[@]}" "${targets[@]}" \
    > artifacts/solve.ndjson 2> logs/solve.stderr
sha256sum artifacts/{statement,solve}.ndjson | tee logs/exports.sha256
python3 -BS "$here/watch.py" compare python3 -BS "$here/inspect_export.py" \
    artifacts/statement.ndjson artifacts/solve.ndjson "${flags[@]}" | tee logs/compare.log
