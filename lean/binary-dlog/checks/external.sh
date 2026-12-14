#!/usr/bin/env bash
# Check exported proof data locally. No network access is needed.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
folder="$(cd -- "$1" && pwd)"
shift
scratch="$(mktemp -d)"
remove_proof_copy() {
    rm -r -- "$scratch"
}
trap remove_proof_copy EXIT
work="$folder"
if [[ -f "$folder/solve.ndjson.zst" ]]; then
    (cd "$folder" && sha256sum -c archives.sha256)
    work="$scratch"
    for entry in statement solve; do
        zstd -qdc "$folder/$entry.ndjson.zst" >"$work/$entry.ndjson"
    done
fi
case "${DLP_STATEMENT:-BinaryDLP}" in
    BinaryDLP) spec="$here" ;;
    BitDLP)    spec="$here/../bare" ;;
    SingleDLP) spec="$here/../priced" ;;
    *) echo "Unknown DLP_STATEMENT" >&2; exit 2 ;;
esac
spec="$(cd "$spec" && pwd)"
bash "$here/identify.sh" "$work" "$spec"
python3 -BS "$here/verify_export.py" "$work/statement.ndjson" "$work/solve.ndjson" \
    --namespace "${DLP_STATEMENT:-BinaryDLP}"
if [[ $# -eq 0 ]]; then set -- nanoda; fi
for checker in "$@"; do
    case "$checker" in
        compare) continue ;;
        nanoda)
            # The configuration's input file is relative to the process.
            (cd "$work" && nanoda_bin "$spec/nanoda.json")
            ;;
        con-ron|con-leche)
            "$checker" --verified --jobs=4 "$work/solve.ndjson"
            ;;
        leanchecker|leanchecker-paranoid)
            "$checker" --from-export "$work/solve.ndjson"
            ;;
        lean4lean)
            if [[ -z "${LEAN4LEAN_433:-}" ]]; then
                echo 'Set LEAN4LEAN_433 to the matching executable.' >&2
                exit 2
            fi
            "$LEAN4LEAN_433" --import "$work/solve.ndjson"
            ;;
        *) echo "Unknown checker $checker" >&2; exit 2 ;;
    esac
    printf '%s accepted the export.\n' "$checker"
done
