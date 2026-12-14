#!/usr/bin/env bash
# Usage: bash priced/export-proof.sh /path/to/lean4export /path/to/generated /new/output
# The second argument is the scratch path printed by priced/run.py.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
tool="$(realpath -- "$1")"
mirror="$(realpath -- "$2")"
test -x "$tool"
test -f "$mirror/QuantPT/PriceNumber.olean"
cmp "$mirror/QuantPT/PublicStatement.lean" "$here/../formal/BinaryPT/PublicStatement.lean"
mkdir -- "$3"
dest="$(cd -- "$3" && pwd)"
cp "$here/SingleStatement.lean" "$here/SingleSolve.lean" "$dest/"
cd "$here/../formal"
export LEAN_SYSROOT
LEAN_SYSROOT="$(lean --print-prefix)"
export LEAN_PATH
LEAN_PATH="$dest:$mirror:$(lake env python3 -BS -c 'import os; print(os.pathsep.join(map(os.path.realpath, os.environ["LEAN_PATH"].split(os.pathsep))))')"
cd "$dest"
for module in SingleStatement SingleSolve; do
    "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$module.olean" "$module.lean"
done
"$tool" SingleStatement -- SingleDLP.PolynomialTime >statement.ndjson
"$tool" SingleSolve -- SingleDLP.polynomial_time >solve.ndjson
python3 -BS "$here/../checks/verify_export.py" statement.ndjson solve.ndjson --namespace SingleDLP
if test -f "$here/exports.sha256"; then
    bash "$here/../checks/identify.sh" "$dest" "$here"
fi
