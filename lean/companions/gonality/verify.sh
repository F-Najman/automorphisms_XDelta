#!/usr/bin/env bash
# Build the shared Hecke prerequisites before running an audit or a focused Lean command.
set -euo pipefail
if [[ $# -lt 2 || $1 != -- ]]; then
  echo "Usage: $0 -- COMMAND [ARG ...]" >&2
  exit 2
fi
shift
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$here/../.." && pwd)
paper60=${PAPER60_BUILD:-"$project"}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
paths=$(cd "$paper60" && lake env printenv LEAN_PATH)
if [[ -n ${LEAN_PATH:-} ]]; then
  paths="$paths:$LEAN_PATH"
fi
export LEAN_PATH="$work:$paths"
for module in GonalityDivisorUniqueness DivisorRigidity HeckeFibres HeckeFibresAnalytic HeckePicard HeckeIndex HeckeScaling HeckeDivisor HeckeBidegree HeckeIteration HeckeCusps HeckeSupportGrowth HeckeReturns; do
  echo "Checking $module"
  lean -j2 -s65536 --root="$here" -o "$work/$module.olean" "$here/$module.lean"
done
"$@"
