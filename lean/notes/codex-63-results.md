# Level 63, two Hecke tests at 2

Based on [the level 63 handoff](codex-level63-handoff.md) at `5482953`.
Both tests are open. Keep both in `Scan.residualJobs` until the analytic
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
0 through 48. These identities use the supplied q tables. Identifying the
tables with the original quadratic combinations is a separate check.

## Focused replay

Use the main project's pinned Lake environment with
`Paper60.IndependentWork.GenusEnumeration.Result` built. From `lean/` run

```bash
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd companions/gonality
for part in Arithmetic Masks A B ABoundary BBoundary AOperators BOperators; do
  m=SectionEightEisen63$part
  lean -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
```

All 28 printed axiom reports used a subset of `propext`, `Classical.choice`
and `Quot.sound`. A separate local check on the extracted definitions of
the job lists and arithmetic functions verified both residual memberships
and definitional equality of the specialized formulas. The joint FLT and
Tau Ceti companion build was unavailable on this machine.
