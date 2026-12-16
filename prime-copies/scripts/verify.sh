#!/bin/sh
# Check the distributed files and compare a fresh run to the transcript.
set -eu
cd "$(dirname "$0")/.."
shasum -a 256 -c SHA256SUMS
observed=$(mktemp "${TMPDIR:-/tmp}/prime-copies-results.XXXXXXXX")
trap 'rm -f "$observed"' EXIT
sh checks/run.sh > "$observed"
diff -u checks/expected.txt "$observed"
echo "Python, Lean and C++ transcript matches."
