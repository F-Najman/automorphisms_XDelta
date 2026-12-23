#!/bin/bash
# usage: ./mrun.sh script.m N [name:=value ...]   -- prepends quads_N.m and runs Magma (capped) in run/
here=$(cd "$(dirname "$0")" && pwd)
s=$1; N=$2; shift 2
tag=$(basename $s .m)_${N}_$(echo "$@" | tr -d ' :=' )
cat "$here/quads_$N.m" "$here/$s" > "$here/run/$tag.m"
cd "$here/run" && timeout ${TMO:-900} systemd-run --user --scope -q -p MemoryMax=40G -p MemorySwapMax=0 magma -b N:=$N "$@" $tag.m > $tag.log 2>&1
