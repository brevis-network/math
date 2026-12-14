#!/usr/bin/env bash
# Rebuild the reduction and the query bound from a clean module directory.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
scratch="$(mktemp -d)"
remove_oracle_check() {
    rm -r -- "$scratch"
}
trap remove_oracle_check EXIT
cd "${ORACLE_FORMAL:-$here/../formal}"
lean --version
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
(cd "$here" && sha256sum Black*.lean ../checks/{Standalone,Coverage,AbstractField}.lean)
for name in Standalone Coverage AbstractField BlackDefs BlackCalls BlackModulus \
        BlackInterpolation BlackRows BlackComputeRows BlackScale BlackBits BlackFind \
        BlackPrepare BlackAnswer BlackReduction BlackLower BlackDecision BlackRegisters \
        BlackSharp BlackTrace BlackRegUpper BlackFlags BlackSolve BlackAudit; do
    case "$name" in
        Black*) source_dir="$here" ;;
        *) source_dir="$here/../checks" ;;
    esac
    printf 'Checking %s.lean\n' "$name"
    lean -DwarningAsError=true -R "$source_dir" -o "$scratch/$name.olean" "$source_dir/$name.lean"
done
if [[ "${ORACLE_REPLAY:-0}" == 1 ]]; then
    LEAN_NUM_THREADS=1 leanchecker --fresh --verbose BlackAudit
fi
printf '%s\n' 'Field reduction and query bounds checked.'
