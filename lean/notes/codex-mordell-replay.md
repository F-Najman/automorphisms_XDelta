# Paper 60 replay handover to Mordell

Use `codex/paper60-five` with this note and its [replay driver](../certificates/eighttrace/replay/run.sh).
The last proof commit at handover was `7193100e14d257fab09156ff4901e409c903c633`
([level 72 A and B](codex-prime-five.md)). Record the actual checkout with
`git rev-parse HEAD`. To freeze this procedure, check out the commit adding this note.

**Run the focused replay for the latest Section 8 work.** It ends at
`PrimeFive` and checks four endpoint files. It does not import Paper 63.
The 63 in Euler's `e63` and `j63` means the modular curve level.
The ordinary and joint companion audits below are separate and do not reach
this private chain.

## Checkouts and inputs

Use a fresh directory, Bash, Git, elan and Python 3.10 or later on PATH.
Keep the repository root including `logs/xdelta/` (510 tracked files).
Checking out just `lean/` breaks the table generators. No ignored certificate,
data file or extra FLT patch needs transferring. The only ignored directories
found in the working repository were `lean/.lake/` and
`lean/vendor/normalizer-lean/.lake/`. Lake regenerates these. The normalizer
source and the manifests are tracked. Keep the pinned manifests.

```bash
set -euo pipefail
ulimit -s 262144
unset LEAN_PATH PAPER60_BUILD OGG_PORT_OLEAN_DIR OGG_PORT_LOG_DIR
export PAPER60_FLT_JOBS=5
root="$HOME/paper60-replay"
mkdir -p "$root"
git clone -b codex/paper60-five https://github.com/F-Najman/automorphisms_XDelta.git "$root/automorphisms_XDelta"
FLT="$root/flt"
git clone https://github.com/anthropics/fermats-last-theorem.git "$FLT"
git -C "$FLT" checkout --detach 6e837e75355538c7f80bab5b956861e86c4eacc2
cd "$root/automorphisms_XDelta/lean"
git rev-parse HEAD
lake exe cache get
```

The cache download saves build time. Use a dedicated fresh FLT clone.
Leave FLT unbuilt until the driver prepares it. Both drivers run the equivalent
of the following command after building Paper 60 dependencies.

```bash
python3 -B "$PWD/companions/ogg-port/prepare.py" "$FLT" "$PWD"
```

[prepare.py](../companions/ogg-port/prepare.py) links the Paper 60 packages
except TauCeti and NormalizerLean, writes `lean-toolchain`, `lakefile.lean`
and `lake-manifest.json` in FLT, and applies these tracked patches in order
from `lean/companions/ogg-port/`.

```text
flt-lean-4.37.patch
flt-newform-lean-4.37.patch
flt-intermediate-hecke-lean-4.37.patch
flt-arithmetic-oldforms-lean-4.37.patch
flt-inertia-lean-4.37.patch
flt-ordinary-lean-4.37.patch
flt-ribet-lean-4.37.patch
flt-specialization-lean-4.37.patch
flt-special-tate-lean-4.37.patch
flt-nebentypus-lean-4.37.patch
```

The first two patches overlap. Let the script handle their application.
[prepare_joint.py](../companions/ogg-port/prepare_joint.py) stages the
additional declaration renames in a separate tree. A fresh preparation
reproduced all 512 locally changed files in Euler's `j63/flt` byte for byte
(509 Lean files and three configuration files). The older `flt-paper60`
checkout differed in 235 files. Recreate the package links on Mordell.

## Focused Section 8 replay

Continue in the same shell in `lean/`. Use an empty work directory outside
the checkout. Keep its absolute path for follow-up audits.

```bash
out=$(mktemp -d "$root/section8.XXXXXXXX")
echo "$out"
bash certificates/eighttrace/replay/run.sh "$FLT" "$out"
```

The driver generates the classical, joint, mixed and prime-3 excerpts,
builds the Lake targets, stages and builds FLT in `$out/flt-joint`, then
compiles the local modules in dependency order into `$out/lib`.
That directory overlays `Paper60.SectionSeven.CM` and
`Paper60.SectionEight.PointCount` and links the remaining Paper 60 objects.
Keep this overlay out of the public audits. A matching ordinary FLT cache
at `$FLT/.lake/paper60-flt/lib/lean` can speed up staging. It is optional.

To inspect the plan without building, use a different empty directory.
To repeat just the audits or the last kernel checks, use the completed build.

```bash
plan=$(mktemp -d "$root/plan.XXXXXXXX")
python3 -B certificates/eighttrace/replay/focused.py "$plan"
wc -l "$plan"/{flt-roots,lake-targets,modules.tsv}
(
  export LEAN_PATH="$(cat "$out/lean-path")"
  python3 -B certificates/eighttrace/replay/focused.py --audit-only "$out/audit"
  for m in SectionEightFiveMulti72 SectionEightFive72AResult SectionEightFive72BResult JointFive PrimeFive
  do
    leanchecker -v "$m"
  done
)
```

The handover plan contained 139 FLT roots, 186 Lake targets and 467 local
modules. All 18 generated source files and the FLT root list matched Euler.
The original FLT log records 4,771 built, 1,806 up to date and zero failed
or blocked. The four audits were rerun on Euler's existing objects. They
checked 128 level-63, 258 mixed, 376 prime-3 and 212 prime-5 axiom reports
(974 across the files, with possible overlap). Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. A fresh source extraction
also compiled `PrimeFive.lean` against cached dependencies. The new driver
has not yet run the entire build from scratch.

### Optional certificate regeneration checks

Lean consumes tracked certificates directly. These checks reproduced the
tables from a clean source extraction. The Sage checks used SageMath 10.2
with its own Python 3.9.19.

```bash
python3 -B certificates/eightpairs/report.py --check
python3 -B certificates/eightpairs/orders.py --check
python3 -B certificates/eighttrace/report.py --check
for gen in prime.py level63work/mixed.py mixed/generate.py three/generate.py
do
  DOT_SAGE=$(mktemp -d) sage -python -B "certificates/eighttrace/$gen" --check
done
```

The level-63 C and D traces are 33 and 45. The pair table's OK and FAIL
labels classify the rows. A mismatch in regeneration exits with an error.

## Public audits including Paper 63

Run from the same `lean/` directory, with the original shell environment
and no private overlay. The Paper 63 pin comes from the
[gonality instructions](../companions/gonality/README.md). Euler's focused
runs used no checkout of this paper. The pin is a commit of the containing
repository. Pass its **built gonality-density subdirectory** to both scripts.

```bash
bash verify.sh
bash companions/ogg-port/replay.sh "$FLT"
git clone https://github.com/F-Najman/formalization_papers.git "$root/formalization_papers"
git -C "$root/formalization_papers" checkout --detach d545bab9ba483111ef6fcb3ef2a490ae46e157b6
P63="$root/formalization_papers/gonality-density"
(cd "$P63" && lake build)
python3 -B companions/gonality/verify-full.py "$P63"
bash companions/ogg-port/replay-joint.sh "$FLT" "$P63"
```

The two projects use Lean `v4.37.0-rc1`, TauCeti
`0f7badd622bda95ada899548faae284fd15f0cde` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The verifier checks Lean and
TauCeti, so pin the Git revision explicitly. The standalone companion
target is `Audit`. The joint script requires the prepared FLT clone, builds
the joint slice, then runs the following for `SectionSevenModularity`.

```bash
python3 companions/gonality/verify-full.py "$P63" --joint "$FLT/.lake/paper60-joint/lib/lean"
```

The public staging test reproduced Euler's joint sources for 188 roots
and 6,755 modules. The complete public builds and Paper 63 audits were
not rerun during handover.

## Euler paths and command record

This section records the incremental build on the original machine.
The local wrappers and absolute paths here are for comparison. On Mordell
use the driver above, which regenerates the sources, import order and search
path and builds the private objects together.

```bash
W=/home/fnajman/Documents/Codex/2026-12-10/are-you-connected-to-my-github/work
repo="$W/automorphisms_XDelta"
cd "$repo/lean"
port="$PWD/companions/ogg-port"
FLT="$W/j63/flt"
export ELAN_HOME="$W/elan" PATH="$W/elan/bin:/opt/miniforge3/bin:$PATH"
ulimit -s 262144
unset LEAN_PATH
lake env python3 -c 'import os
print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))' > "$W/e63/lp"
python3 -B certificates/eighttrace/level63work/focused.py "$W/e63/local"
python3 -B certificates/eighttrace/level63work/joint_focus.py "$W/j63/src"
python3 -B certificates/eighttrace/mixed/focused.py "$W/e35"
python3 -B certificates/eighttrace/three/focused.py "$W/j63/src" "$W/t3/source"
cp "$W/t3/source/ThreeTransfer.lean" "$W/t3/ThreeTransfer.lean"
```

Euler's `j63/flt-roots` is identical to the focused plan's `flt-roots`.
The original FLT build command after staging was as follows.

```bash
export OGG_PORT_OLEAN_DIR="$W/j63/joint/lib/lean" OGG_PORT_LOG_DIR="$W/j63/joint/logs"
export MALLOC_MMAP_MAX_=0 MALLOC_ARENA_MAX=1 LEAN_NUM_THREADS=2
(
  export LD_PRELOAD="$W/j63/alloc.so"
  export LEAN_PATH="$W/j63/lib:$OGG_PORT_OLEAN_DIR:$W/e63:$(cat "$W/e63/lp")"
  cd "$W/j63/joint/src"
  /opt/miniforge3/bin/python3 -uB "$port/build_slice.py" -j 5 $(cat "$W/j63/flt-roots") > "$W/j63/buildflt.log" 2>&1
)
```

The early companion build used `CheckScanCriterion CheckEightScan` as roots.
The late level-72 calls from the repository root were

```bash
cd "$repo"
bash ../t5/gen --check
bash ../t5/check Multi72
bash ../t5/check 72A 72AExpansion 72B 72BExpansion
bash ../t5/joint SectionEightFive72AResult SectionEightFive72BResult JointFive PrimeFive
bash ../t5/audit
bash ../t5/verify SectionEightFiveMulti72 SectionEightFive72AResult SectionEightFive72BResult JointFive PrimeFive
```

Here are the underlying commands with timing and per-module log redirection
omitted. The four-file audit command includes the earlier prime-5 report check.

```bash
DOT_SAGE=$(mktemp -d) sage -python -B lean/certificates/eighttrace/three/generate.py --check
cd "$repo/lean"
(
  export LEAN_PATH="$W/t5:$W/t3:$W/e35:$W/e63/local:$W/e63:$(cat "$W/e63/lp")"
  export LD_PRELOAD="$W/lean-olean-allocator.so"
  for suffix in Multi72 72A 72AExpansion 72B 72BExpansion
  do
    m="SectionEightFive$suffix"
    lean -j1 -s65536 -R companions/gonality -o "$W/t5/$m.olean" "companions/gonality/$m.lean"
  done
)
(
  export LEAN_PATH="$W/t5:$W/t3:$W/e35:$W/j63/lib:$OGG_PORT_OLEAN_DIR:$W/e63/local:$W/e63:$(cat "$W/e63/lp")"
  export LD_PRELOAD="$W/j63/alloc.so"
  for m in SectionEightFive72AResult SectionEightFive72BResult JointFive PrimeFive
  do
    dir=certificates/eighttrace/five
    if test -f "companions/gonality/$m.lean"; then dir=companions/gonality; fi
    lean -j2 -s65536 -R "$dir" -o "$W/t5/$m.olean" "$dir/$m.lean"
  done
  lean -j2 -s65536 certificates/eighttrace/five/Endpoints.lean > "$W/t5/endpoints.log"
  python3 -B certificates/eighttrace/replay/focused.py --audit-only "$W/t5/audit-logs"
  for m in SectionEightFiveMulti72 SectionEightFive72AResult SectionEightFive72BResult JointFive PrimeFive
  do
    leanchecker -v "$m"
  done
)
```

Euler had a Linux `vm.max_map_count` of 65530. Its optional
[allocator shim](../certificates/eighttrace/replay/euler-alloc.c) makes Lean
use its built-in read and relocation fallback for a fraction of fixed file
mappings. The driver omits this host-specific workaround. The two Euler
libraries can be rebuilt from `lean/` as follows if needed.

```bash
shim=certificates/eighttrace/replay/euler-alloc.c
cc -O2 -shared -fPIC -o "$W/j63/alloc.so" "$shim"
sed 's/% 3 == 0/% 8 == 0/' "$shim" | cc -O2 -shared -fPIC -x c - -o "$W/lean-olean-allocator.so"
```

## Other published branches

`codex/paper60-next-bounds` was fast-forwarded from the level-96 checkpoint
to `5482953`. The older checkouts are preserved separately.

| Branch | Commit | Contents |
| --- | --- | --- |
| `codex/paper60-squarefree-cm` | `a2eba84` | Six previously untracked files |
| `codex/paper60-x16-quintic` | `9fdc38b` | Five edits and forty previously untracked files including two scratch modules |
| `codex/paper60-multiplicity-review` | `1f71f6b` | Clean review checkout |

The first two snapshots were preserved as found and have not been reverified.
Of their 51 files, 46 match the current proof branch, three are older versions
and two are scratch work. Keep the current proofs when integrating.
