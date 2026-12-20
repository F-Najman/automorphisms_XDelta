# Theorem 1.1 and the five corollaries

The numbering follows the December 20 manuscript (Overleaf revision
`71261d1`). Import [Paper60Corollaries](../certificates/eighttrace/inert/Paper60Corollaries.lean)
in the joint companion. The names below are in
`Paper60.OggPort.Corollaries`.

| Manuscript | Declaration | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | `classification` | `Paper60.AnalyticTheorem11` |
| Theorem 1.1 | `arithmetic ι` | Classification on the arithmetic Fourier field for each embedding, with genus 9 and counts 96, 48, 48 at the intermediate level 63 |
| Corollary 1.2 | `genus_x1_fourier_iff`, `corollary12` | Exact range, order, generators for every Atkin–Lehner system, normality of the diamonds and unique descent to X₀(N) |
| Corollary 1.3 | `corollary13` | Precisely the two level-37 exceptions at squarefree level |
| Corollary 3.4 | `corollary34` | Cyclotomic descent and diamond conjugation for every lift of a square |
| Corollary 10.4 | `corollary104` | Normalizer containment, special order formula, exact-divisor criterion when 4 and 9 do not divide the level, and unique descent |
| Corollary 10.6 | `corollary106` | General order formula for each nonexceptional pair of genus at least two |

The arithmetic group consists of automorphisms of
`xHFunctionFieldBar N Δ` over the algebraic closure of ℚ.
[Descent](../companions/gonality/CorollaryFourierDescent.lean) is equality
on the included function field, even when X₀(N) has genus zero or one.
[Corollary 3.4](../companions/gonality/CorollaryOrders.lean) assumes
`2 * finrank ℂ (cmSubspaceDelta N Δ) < g - 1`. Comparing this space
with the geometric CM factor of the Jacobian and comparing the Fourier
model with the marked moduli model are separate tasks.

## Proof dependencies

[CorollariesAfterTraces](../certificates/eighttrace/inert/CorollariesAfterTraces.lean)
proves Corollary 1.2 and the exclusion of other lifts at 63 and 108 in
Remark 9.2 independently of the remaining order proofs. In
`Paper60.OggPort` see `genus_x1_iff`, `corollary12_analytic_complete`,
`corollary12_fourier_complete` and `remark92_fourier`.

[CorollaryOrderInputs](../certificates/eighttrace/inert/CorollaryOrderInputs.lean)
checks all 23 remaining pairs at revision `40aa386` against existing
proofs. For a full subgroup the size suffices. For a Table 1 subgroup
the proof checks the generators and index using `table_match`.
`Scan.corollary_orders` discharges the last input to
`theorem11_iff_orders_after_traces`. Neither the classification nor
the five corollaries take an outstanding order hypothesis. Once the
shared lists have been updated, the integrator can replace the local
registration with `analyticTheorem11_of_empty_orders` and keep the same
two public declarations.

## Joint replay

Use Lean 4.37.0-rc1. Start in `lean/` with the full public
`SectionEightEisenResults` and its dependencies on `LEAN_PATH`. Include
the joint FLT objects for the point-count theorems. The FLT checkout
prepared by `companions/ogg-port/prepare.py` needs the existing X₀(84)
patch. The joint staging driver renames five FLT declarations in the
scheme Frobenius module when that module is present. The joint roots
from `companions/ogg-port/Check*.lean` cover all additional FLT imports.

The public plan extends the [joint trace build](2026-12-20-complete-traces.md#reproduction).
Its `lake-targets` and `flt-roots` list external imports. Check those
dependencies before the loop. Reuse existing public objects for any
modules already built from the same sources and dependencies.

```bash
set -eu
plan=$(mktemp -d)
driver=certificates/eighttrace/replay
python3 -B "$driver/focused.py" --corollaries "$plan"
mkdir "$plan/lib"
export LEAN_PATH="$plan/lib:$LEAN_PATH"
ulimit -s 262144
while IFS=$'\t' read -r name root src; do
  obj="$plan/lib/${name//.//}.olean"
  mkdir -p "$(dirname "$obj")"
  lean -j2 -s65536 -R "$root" -o "$obj" "$src"
done < "$plan/modules.tsv"
lean -j2 -s65536 "$driver/CorollaryAudit.lean"
```

At the parent revision the public trace plan has 201 modules. The extended
plan has 259, including seven new proof modules. The separate
[audit](../certificates/eighttrace/replay/CorollaryAudit.lean) prints the
statements and eleven axiom reports. In the incremental build all eleven
use only `propext`, `Classical.choice` and `Quot.sound`. All seven new
modules passed `LeanChecker.replayFromImports` against the joint imports.
A clean build of the whole dependency tree belongs to the release replay.
