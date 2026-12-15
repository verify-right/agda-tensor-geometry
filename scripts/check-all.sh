#!/bin/bash
# Check every module of agda-tensor-geometry, one at a time, with a heap limit and a time limit.
# Usage: scripts/check-all.sh LIBRARY_FILE [AGDA] [LOG]
#   LIBRARY_FILE  a file listing the .agda-lib files of the standard library, the dependencies and this repository
#                 (see docs/REPRODUCING.md for the exact revisions)
#   AGDA          the agda executable (default: agda); its --version is recorded in the log
#   LOG           output log (default: check-all.log)
set -u
LIB=${1:?library file}
AGDA=${2:-agda}
LOG=${3:-check-all.log}
cd "$(dirname "$0")/.."
{ "$AGDA" --version | head -1; echo "library file: $LIB"; date -u +%FT%TZ; git rev-parse HEAD; } > "$LOG"
fail=0
for f in $(find src -name '*.agda' | sort); do
  start=$(date +%s)
  out=$(timeout 300 "$AGDA" +RTS -M8G -RTS --library-file="$LIB" "$f" 2>&1); rc=$?
  secs=$(( $(date +%s) - start ))
  if [ $rc -ne 0 ] || echo "$out" | grep -q "error"; then
    echo "FAIL $f rc=$rc ${secs}s" >> "$LOG"; echo "$out" | grep -A6 error | head -12 >> "$LOG"; fail=1
  else
    echo "ok $f ${secs}s" >> "$LOG"
  fi
done
echo "DONE fail=$fail" >> "$LOG"
exit $fail
