#!/usr/bin/env bash
# Usage: bash pack.sh EXPORT_DIRECTORY NEW_ARCHIVE_DIRECTORY [ZSTD_LEVEL]
set -euo pipefail
src=$(realpath "$1")
mkdir -- "$2"
dest=$(realpath "$2")
level="${3:-17}"
(cd "$src" && sha256sum -c logs/exports.sha256)
for name in statement solve; do
    zstd -q --single-thread "-$level" "$src/artifacts/$name.ndjson" -o "$dest/$name.ndjson.zst"
done
cp -- "$src/logs/exports.sha256" "$dest/"
if [[ -f "$src/logs/compare.log" ]] && grep -q '^Direct binding' "$src/logs/compare.log"; then
    printf 'linked\n' > "$dest/mode"
else
    printf 'raw\n' > "$dest/mode"
fi
(cd "$dest" && sha256sum statement.ndjson.zst solve.ndjson.zst mode exports.sha256 > archives.sha256)
