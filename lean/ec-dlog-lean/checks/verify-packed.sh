#!/usr/bin/env bash
# Usage: bash verify-packed.sh ARCHIVE_DIRECTORY CHECKER_BIN NEW_DIRECTORY [nanoda con-leche ...]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
archive=$(realpath "$1")
checkers=$(realpath "$2")
mkdir -- "$3"
out=$(realpath "$3")
shift 3
(cd "$archive" && sha256sum -c archives.sha256)
cd "$out"
mkdir artifacts logs
for name in statement solve; do
    zstd -qdc "$archive/$name.ndjson.zst" > "artifacts/$name.ndjson"
done
cp -- "$archive/exports.sha256" logs/
sha256sum -c logs/exports.sha256
mode=$(cat "$archive/mode")
case "$mode" in
  raw) opts=() ;;
  linked) opts=(--linked) ;;
  *) echo "Unexpected proof mode" >&2; exit 2 ;;
esac
if cmp -s logs/exports.sha256 "$here/logs/$mode-exports.sha256"; then
    printf 'The two exports match the hashes recorded in the verification kit.\n'
else
    printf 'The exports differ from this kit. Rechecking the supplied bytes.\n' >&2
fi
python3 -BS "$here/watch.py" compare python3 -BS "$here/inspect_export.py" \
    artifacts/statement.ndjson artifacts/solve.ndjson "${opts[@]}" | tee logs/compare.log
bash "$here/check-kernels.sh" "$out" "$checkers" "$@"
