#!/usr/bin/env bash
# Compile every Lean file under tests/ and validation/lean/, a few at a time.
#
#     bash scripts/compile_examples.sh
#
# Run it after `lake build`. These files are not roots of the Lake library, so
# `lake build` does not compile them. A new file is picked up by itself: there
# is no list to extend. Every failing file is reported, and the script then
# exits with an error. JOBS sets how many files compile at once.
set -euo pipefail
cd "$(dirname "$0")/.."

jobs="${JOBS:-$(nproc 2>/dev/null || echo 4)}"
if [ "$jobs" -gt 6 ]; then jobs=6; fi

compile_one() {
  if output=$(lake env lean "$1" 2>&1); then
    echo "ok   $1"
  else
    printf 'FAIL %s\n%s\n' "$1" "$output"
    return 1
  fi
}
export -f compile_one

find tests validation/lean -name '*.lean' -print0 | sort -z |
  xargs -0 -P "$jobs" -I{} bash -c 'compile_one "$1"' _ {}
