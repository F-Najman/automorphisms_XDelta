#!/usr/bin/env bash
# Focused Section 8 reconstruction. Keep its objects out of the public joint build.
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "Usage: $0 DEDICATED_FLT_CHECKOUT EMPTY_WORK_DIRECTORY" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
flt=$(cd "$1" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
cd "$here/../../.."
port="$PWD/companions/ogg-port"
ulimit -s 262144
unset LEAN_PATH
python3 -B "$here/focused.py" "$work"
mapfile -t roots < "$work/flt-roots"
mapfile -t targets < "$work/lake-targets"
lake build "${targets[@]}"
python3 -B "$port/prepare.py" "$flt" "$PWD"
lp=$(lake env python3 -c 'import os
print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
# Do not reuse the prepared FLT cache across different pins.
joint="$work/flt-joint"
cache=${OGG_PORT_OLEAN_DIR:-"$flt/.lake/paper60-flt/lib/lean"}
cache=$(realpath -m "$cache")
export OGG_PORT_OLEAN_DIR="$joint/lib/lean" OGG_PORT_LOG_DIR="$joint/logs"
(
  cd "$flt"
  python3 -B "$port/prepare_joint.py" "$joint" "$cache" "${roots[@]}"
  cd "$joint/src"
  export LEAN_PATH="$OGG_PORT_OLEAN_DIR:$lp"
  python3 -uB "$port/build_slice.py" -j "${PAPER60_FLT_JOBS:-5}" "${roots[@]}"
)

# Lean chooses one directory for the whole Paper60 namespace. Share the
# unchanged objects and leave both private module names free in the overlay.
lib="$work/lib"
mkdir -p "$lib" "$work/logs"
python3 - "$lib" <<'PY'
from pathlib import Path
import sys
base = Path(".lake/build/lib/lean").resolve()
overrides = {"Paper60/SectionSeven/CM", "Paper60/SectionEight/PointCount"}
for path in (base / "Paper60").rglob("*"):
    rel = path.relative_to(base)
    if path.is_file() and str(rel).split(".", 1)[0] not in overrides:
        dst = Path(sys.argv[1]) / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.symlink_to(path)
PY
export LEAN_PATH="$lib:$OGG_PORT_OLEAN_DIR:$lp"
printf '%s\n' "$LEAN_PATH" > "$work/lean-path"
while IFS=$'\t' read -r name root src; do
  obj="$lib/${name//.//}.olean"
  mkdir -p "$(dirname "$obj")"
  echo "Checking $name"
  if [[ -L $obj || -e $obj ]]; then
    echo "Unexpected existing object $obj" >&2
    exit 1
  fi
  lean -j1 -s65536 -R "$root" -o "$obj" "$src" > "$work/logs/$name.log" 2>&1 || {
    tail -40 "$work/logs/$name.log" >&2
    exit 1
  }
done < "$work/modules.tsv"
python3 -B "$here/focused.py" --audit-only "$work/audit"
