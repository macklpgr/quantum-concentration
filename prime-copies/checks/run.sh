#!/bin/sh
# From the release root. Do not overwrite the expected transcript.
set -eu
# Verify the actual binary, including when it was installed without Elan.
case "$(lean --version)" in
    *"version 4.24.0,"*"commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b"*) ;;
    *) echo "Expected Lean 4.24.0 at commit 797c613e" >&2; exit 1 ;;
esac
python3 -I -B -S checks/protocol.py
python3 -I -B -S checks/instrument.py
python3 -I -B -S checks/binary.py
python3 -I -B -S checks/words.py
python3 -I -B -S checks/converse.py
python3 -I -B -S checks/extra.py
cd checks
objects=$(mktemp -d "${TMPDIR:-/tmp}/prime-copies.XXXXXXXX")
cleanup() {
    rm -f "$objects/Compression.olean" "$objects/Cancellation.olean" "$objects/obstruction"
    rmdir "$objects"
}
trap cleanup EXIT
export LEAN_PATH="$objects"
lean -j1 Slope.lean
lean -j1 -o "$objects/Compression.olean" Compression.lean
lean -j1 -o "$objects/Cancellation.olean" Cancellation.lean
lean -j1 Series.lean
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic obstruction.cpp -o "$objects/obstruction"
"$objects/obstruction"
