#!/usr/bin/env bash
# Verify the bit formulation after lake build BinaryPT.Solve.
# To export as well, pass the path to lean4export and an output folder.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
scratch="$(mktemp -d)"
remove_bit_check() {
    rm -r -- "$scratch"
}
trap remove_bit_check EXIT
if [[ $# -eq 2 ]]; then
    exe="$(realpath "$1")"
    mkdir -p -- "$2"
    dest="$(cd -- "$2" && pwd)"
elif [[ $# -ne 0 ]]; then
    echo 'Usage: bash bare/check.sh [path-to-lean4export output-directory]' >&2
    exit 2
fi

cd "${BITDLP_FORMAL:-$here/../formal}"
lean --version
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
sha256sum BinaryPT/{PublicStatement,Solve}.lean
(cd "$here" && sha256sum BitDLP*.lean ../checks/{Standalone,Coverage}.lean)

# Start with an empty search path for the problem itself.
LEAN_PATH= lean -DwarningAsError=true -R "$here" -o "$scratch/BitDLPStatement.olean" "$here/BitDLPStatement.lean"
if [[ $# -eq 2 ]]; then
    LEAN_PATH="$scratch" "$exe" BitDLPStatement -- BitDLP.PolynomialTime >"$dest/statement.ndjson"
fi
lib="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$scratch:$lib"
for name in Standalone Coverage BitDLPArithmetic BitDLPValid BitDLPNumbers BitDLPTape \
        BitDLPReverse BitDLPBridge BitDLPEquivalence BitDLPSolve BitDLPAudit; do
    source_dir="$here"
    if [[ "$name" == Standalone || "$name" == Coverage ]]; then source_dir="$here/../checks"; fi
    printf 'Checking %s.lean\n' "$name"
    lean -DwarningAsError=true -R "$source_dir" -o "$scratch/$name.olean" "$source_dir/$name.lean"
done
if [[ "${BITDLP_REPLAY:-0}" == 1 ]]; then
    LEAN_NUM_THREADS=1 leanchecker --fresh --verbose BitDLPSolve
fi
if [[ $# -eq 2 ]]; then
    "$exe" BitDLPSolve -- BitDLP.polynomial_time >"$dest/solve.ndjson"
    DLP_STATEMENT=BitDLP bash "$here/../checks/external.sh" "$dest" compare
fi
printf '%s\n' 'Bit formulation checks passed.'
