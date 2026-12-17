# Level 63, two Hecke tests at 2

Based on [the level 63 handoff](codex-level63-handoff.md) at `5482953`.
The two classical trace bounds are proved. The applications to modularity
in the joint environment remain open. Keep both in `Scan.residualJobs` until the analytic
trace bounds are proved in the joint environment.

| Family | Mask | Generator | Dimension of candidate subspace | Matrix trace |
| --- | --- | --- | --- | --- |
| A | `0x4490014002800922` | 11 | 12 | 30 |
| B | `0x6880800180010116` | 2 | 12 | 30 |

## Checked in Lean 4.37.0-rc1

The two namespaces are `Paper60.OggPort.Scan.Eisen.Level63A` and
`Paper60.OggPort.Scan.Eisen.Level63B`. [Masks](../companions/gonality/SectionEightEisen63Masks.lean)
proves `valid`, `size` and `sturm` using the project's genus enumeration.
The subgroup orders are 12 and the coefficient bound is 48.

[A](../companions/gonality/SectionEightEisen63A.lean) and
[B](../companions/gonality/SectionEightEisen63B.lean) use the output of
`sage -python certificates/eighttrace/level63_candidates.py MASK` with
`Pair 63` spelled `Arithmetic63.Pair`. Both files prove `generates`,
`rotates`, `weights`, `units`, `degree_bound`, `pivots` and `traceChecked`.
For `Eisen.invariant_cycle` take r = 6 and use `Arithmetic63.forward`,
`Arithmetic63.prev` and `Arithmetic63.cycle`. For `Eisen.certificate` take
the multiplier 63504, matrix W and inverse of 2 equal to 32. The trace
of D A² is 30. This calculation alone gives no bound on the cusp space.

[A cusp checks](../companions/gonality/SectionEightEisen63ABoundary.lean)
and [B cusp checks](../companions/gonality/SectionEightEisen63BBoundary.lean)
prove `atInfinity` and `atZero`. Together with `units` these give the three
fields of `UnitRow.Boundary`. For `UnitRow.quad_cusp` the periods proof is
`UnitRow.periods_pending.2.2.2.2.2.1`.

[A operators](../companions/gonality/SectionEightEisen63AOperators.lean)
and [B operators](../companions/gonality/SectionEightEisen63BOperators.lean)
prove `heckeChecked` and `diamondChecked` for all twelve rows in degrees
0 through 48. [A coefficients](../companions/gonality/SectionEightEisen63ACoefficients.lean)
and [B coefficients](../companions/gonality/SectionEightEisen63BCoefficients.lean)
prove `expanded (i : Fin 12) (n : Fin 97) : Arithmetic63.jet e (w i) n = q i n`.
This checks all 2,328 coefficients used in the two certificates.

## Classical trace bounds

[SectionEightEisen63Norm](../companions/gonality/SectionEightEisen63Norm.lean)
proves `Level63A.norm_trace` and `Level63B.norm_trace` without hypotheses.
In each case the real part of the trace of ⟨2⟩⁻¹ T₂² on the full weight-two
cusp space for ΓΔ(63) is at least 30. The two `strict_trace` theorems also
give zero imaginary part and strict inequality against (2 + 1)² = 9.
The proof constructs twelve cusp forms in each space. The pivot matrix
certifies independence and the Sturm bound proves stability under T₂
and the inverse diamond. The Petersson trace inequality on their span
gives the lower bound on the full space.

## Focused replay

Use the main project's pinned Lake environment with
`Paper60.IndependentWork.GenusEnumeration.Result` built. From `lean/` run

```bash
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd companions/gonality
for part in Arithmetic Masks A B ABoundary BBoundary AOperators BOperators ACoefficients BCoefficients; do
  m=SectionEightEisen63$part
  lean -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
cd ../..
python3 -B certificates/eighttrace/level63work/compat.py > "$out/Compat.lean"
lean -j1 -s65536 "$out/Compat.lean"
```

All 31 combined axiom reports used a subset of `propext`, `Classical.choice`
and `Quot.sound`. A separate local check on the extracted definitions of
the job lists and arithmetic functions verified both residual memberships
and definitional equality of the specialized formulas. The joint FLT and
Tau Ceti companion build was unavailable on this machine.

### Replay on the classical cusp spaces

Continue from `lean/` with the numerical objects in `$out`. The two
[temporary prefixes](../certificates/eighttrace/level63work/focused.py)
isolate the eta coefficient lemmas and `matrix_trace_bound` from the FLT
imports. They contain the original proofs and introduce no assumptions.
Use a private directory for these objects because the joint build uses
the complete modules with the same names.

```bash
lake build Paper60.IndependentWork.HeckeInclusion.Result \
  TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
focus=$(mktemp -d)
python3 -B certificates/eighttrace/level63work/focused.py "$focus"
(
  export LEAN_PATH="$focus:$out:$(lake env printenv LEAN_PATH)"
  for part in Eta Eisenstein EisenUnit EisenBoundary EisenForms EisenCycle \
              EisenTrace EisenPeriods Eisen63Norm; do
    m=SectionEight$part
    src=companions/gonality
    if test -f "$focus/$m.lean"; then src=$focus; fi
    lean -j2 -s65536 -R "$src" -o "$focus/$m.olean" "$src/$m.lean"
  done
  leanchecker -v SectionEightEisen63Norm
)
```

Local verification used the pinned Tau Ceti sources with the missing
dependencies compiled in a private directory. The kernel replay of
`SectionEightEisen63Norm` passed. The combined audit covered 39 declarations,
including `invariant`, `boundary`, `norm_trace` and `strict_trace` for each
mask. All used only the three standard axioms above or a subset.

## Joint replay still needed

[Joint.lean](../certificates/eighttrace/level63work/Joint.lean) applies
`Scan.trace_comparison` to the proved classical bounds, then uses
`Scan.both_of_trace_job`. This file has not been compiled here. Follow the [joint setup](2026-12-17-eisenstein.md#verification) and
add the directory containing the ten numerical objects to the joint
`LEAN_PATH`. From `lean/` run

```bash
work=certificates/eighttrace/level63work
joint63=$(mktemp -d)
export LEAN_PATH="$joint63:$out:$LEAN_PATH"
lean -j2 -s65536 -R companions/gonality -o "$joint63/SectionEightEisen63Norm.olean" \
  companions/gonality/SectionEightEisen63Norm.lean
python3 -B "$work/compat.py" --joint > "$out/JointCompat.lean"
lean -j1 -s65536 "$out/JointCompat.lean"
lean -j1 -s65536 "$work/Joint.lean"
```

Check the reports for `trace_bound`, `trace_test` and `modular` for both
families. The targets are `(30 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide)`,
`TraceTest job valid` and `both 63 (maskSub _ valid)`. Since the threshold
is 9, the bound suffices. The exact trace on the full genus-17 space is
not required. After a successful replay the integrator can add the
corresponding `((63,mask,12),2)` entries to `eisenJobs`. Move the two
`residual` checks out of the replay at that point, since membership
changes when the jobs are removed from the residual list.

## Numerical candidates for the other two masks

[The mixed product search](../certificates/eighttrace/level63work/mixed.py)
allows the second index to have gcd 7 with 63. Keep the first index a unit.
These two candidates still need Lean proofs.

| Mask | Generator | Dimension | Minor multiplier | Candidate trace |
| --- | ---: | ---: | ---: | ---: |
| `0x40840a0420502102` | 13 | 13 | 206388 | 33 |
| `0x40a05020040a0502` | 10 | 17 | 63504 | 45 |

From `lean/` run `sage -python -B certificates/eighttrace/level63work/mixed.py`.
Append one hexadecimal mask to print the 180 pairs, weights, coefficients
through degree 96 and matrices. Both runs checked the minor and the
operator identities through degree 48. The characteristic polynomials
of T₂ and ⟨2⟩⁻¹ T₂² agreed with an independent computation on the plus
part of the cuspidal modular symbols in Sage.

The new issue is the boundary formula. For a unit lower-left entry,
replace the polynomial using the inverse of the index by the sum of
the beta coefficients over each fiber of multiplication by the index,
with the same sign convention on both factors. For a lower-left entry
of gcd 7, pair the first three products in each mixed orbit with the
last three. Both generators cube to 55 modulo 63. This fixes the
second index and negates the first modulo 7, so the two beta factors
from the first index cancel. Formalize this cancellation before trying
to apply the trace argument. The existing `UnitRow.quad_cusp` requires
both indices to be units.
