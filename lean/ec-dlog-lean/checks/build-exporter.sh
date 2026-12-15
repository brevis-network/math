#!/usr/bin/env bash
# Build the unmodified official exporter for the pinned Lean release.
# Usage: bash build-exporter.sh NEW_DIRECTORY [LOCAL_TARBALL]
set -euo pipefail
revision=12581a6b680d8478175596338eb2d53383a323e3
archive_digest=49e449887e6d579f5b4664626d7f55b64a844038028ce3047eb98af33ac50343
mkdir -- "$1"
target=$(realpath "$1")
if [[ $# -gt 1 ]]; then
    cp -- "$2" "$target/exporter.tar.gz"
else
    curl --fail --location --silent --show-error --retry 2 \
        "https://codeload.github.com/leanprover/lean4export/tar.gz/$revision" \
        -o "$target/exporter.tar.gz"
fi
cd "$target"
printf '%s  exporter.tar.gz\n' "$archive_digest" | sha256sum -c -
tar -xzf exporter.tar.gz --strip-components=1
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.30.0-rc2"
unset LEAN_PATH
export LEAN_NUM_THREADS=1
export LAKE_JOBS=1
lean --version | tee lean-version.txt
grep -q '3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc' lean-version.txt
lake build lean4export
sha256sum .lake/build/bin/lean4export
