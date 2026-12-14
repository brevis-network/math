#!/usr/bin/env bash
# Recreate two exports from the Lean project. Run after building the project.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
exe="$(realpath "$1")"
mkdir -p -- "$2"
dest="$(cd -- "$2" && pwd)"
cd "$here/../formal"
lake env "$exe" BinaryPT.PublicStatement -- BinaryDLP.PolynomialTime >"$dest/statement.ndjson"
lake env "$exe" BinaryPT.Solve -- BinaryDLP.polynomial_time >"$dest/solve.ndjson"
bash "$here/identify.sh" "$dest"
python3 -BS "$here/verify_export.py" "$dest/statement.ndjson" "$dest/solve.ndjson"
