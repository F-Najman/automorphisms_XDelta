#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then
  echo "Usage: $0 PATH_TO_PINNED_FLT_CHECKOUT" >&2
  exit 2
fi
port=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$port/../.." && pwd)
export PAPER60_BUILD=${PAPER60_BUILD:-"$project"}
flt=$(cd "$1" && pwd)
# Lake discovers dependencies recursively before Lean starts.
ulimit -s 262144
# The gonality checks run by verify.sh below import TauCeti modules that Paper60 does not build.
mapfile -t tau_targets < <(awk '/^import TauCeti\./ {print "+" $2}' "$port"/Check*.lean "$port"/../gonality/*.lean | sort -u)
(cd "$PAPER60_BUILD" && lake build Paper60 Paper60.X84Hecke.Result "${tau_targets[@]}")
python3 "$port/prepare.py" "$flt" "$PAPER60_BUILD"
cd "$flt"
export OGG_PORT_OLEAN_DIR=${OGG_PORT_OLEAN_DIR:-"$flt/.lake/paper60-flt/lib/lean"}
mapfile -t roots < <(awk '/^import (Definitions|Theorems|P2M)\./ {print $2}' "$port"/Check*.lean | sort -u)
lake env python3 "$port/build_slice.py" -j "${PAPER60_FLT_JOBS:-8}" "${roots[@]}"
lake env bash -c '
  export LEAN_PATH="$OGG_PORT_OLEAN_DIR:$LEAN_PATH"
  bash "$1/../gonality/verify.sh" -- python3 "$1/audit.py" "$2"
' _ "$port" "$flt/.lake/paper60-companion-audit"
