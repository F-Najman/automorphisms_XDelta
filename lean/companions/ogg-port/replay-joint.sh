#!/usr/bin/env bash
# Run after the ordinary FLT and gonality builds. Keep the two original builds intact.
set -euo pipefail
if [[ $# -ne 2 ]]; then
  echo "Usage: $0 PREPARED_FLT_CHECKOUT BUILT_PAPER63_CHECKOUT" >&2
  exit 2
fi
port=$(cd "$(dirname "$0")" && pwd)
flt=$(cd "$1" && pwd)
paper63=$(cd "$2" && pwd)
joint="$flt/.lake/paper60-joint"
cache=${OGG_PORT_OLEAN_DIR:-"$flt/.lake/paper60-flt/lib/lean"}
ulimit -s 262144
# The joint trace certificates use additional TauCeti cusp and weight-one modules, and the
# public trace families behind the corollaries import a few further Paper60 modules.
# The marked moduli companion (companions/moduli) is built only here, on the joint objects.
# It also imports normalizer-lean modules that the Paper60 library need not build.
families="$port/../../certificates/eighttrace"
moduli="$port/../moduli"
mapfile -t tau_targets < <(awk '/^import (TauCeti|Paper60|NormalizerDelta|NormalizerLean)\./ {print "+" $2}' \
  "$port"/../gonality/*.lean "$families"/{level63work,mixed,three,five,seven,inert}/*.lean \
  "$moduli"/*.lean | sort -u)
(cd "$port/../.." && lake build "${tau_targets[@]}")
cd "$flt"
if [[ $(git rev-parse HEAD) != 6e837e75355538c7f80bab5b956861e86c4eacc2 ]]; then
  echo "Use the pinned FLT checkout from replay.sh." >&2
  exit 1
fi
git apply --reverse --check "$port/flt-nebentypus-lean-4.37.patch"
mapfile -t roots < <(awk '/^import (Definitions|Theorems|P2M)\./ {print $2}' \
  "$port"/*.lean "$moduli"/*.lean | sort -u)
# The FLT modules first needed by companions/moduli have Lean 4.37 proof repairs, applied
# to their staged copies.
python3 -B "$port/prepare_joint.py" --patch "$moduli/flt-moduli-lean-4.37.patch" \
  "$joint" "$cache" "${roots[@]}"
export OGG_PORT_OLEAN_DIR="$joint/lib/lean"
export OGG_PORT_LOG_DIR="$joint/logs"
paths=$(lake env python3 -c 'import os
print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
(
  cd "$joint/src"
  export LEAN_PATH="$OGG_PORT_OLEAN_DIR:$paths"
  python3 "$port/build_slice.py" -j "${PAPER60_FLT_JOBS:-8}" "${roots[@]}"
)
cd "$port/../.."
# PAPER60_JOINT_WORK keeps the companion objects for an incremental rerun.
python3 companions/gonality/verify-full.py "$paper63" --joint "$OGG_PORT_OLEAN_DIR" --corollaries \
  -j "${PAPER60_JOINT_JOBS:-1}" ${PAPER60_JOINT_WORK:+--work "$PAPER60_JOINT_WORK"}
