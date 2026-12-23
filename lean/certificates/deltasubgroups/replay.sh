#!/usr/bin/env bash
# From lean/ after building Paper60.IndependentWork.GenusEnumeration.Result
#   lake env bash certificates/deltasubgroups/replay.sh
# Optionally pass a fresh output directory to keep the generated Lean modules.
set -euo pipefail
ulimit -s 262144
source_dir=$(cd "$(dirname "$0")" && pwd)
if [[ $# -eq 0 ]]; then
  out=$(mktemp -d)
  trap 'rm -rf -- "$out"' EXIT
elif [[ $# -eq 1 ]]; then
  mkdir "$1"
  out=$(cd "$1" && pwd)
else
  echo 'Expected at most one argument, a new output directory' >&2
  exit 2
fi
paths=$(python3 -c 'import os
print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
export LEAN_PATH="$out:$paths"
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 -B "$source_dir/check.py" --lean "$out"
cd "$source_dir"
lean -j1 -s65536 -o "$out/Count.olean" Count.lean
cd "$out"
printf '%s\n' Level*.lean | sort -Vr | xargs -P "${PAPER60_COUNT_JOBS:-1}" -n1 \
  bash -c 'lean -j1 -s65536 -o "${1%.lean}.olean" "$1"' _
lean -j1 -s65536 -o Total.olean Total.lean
