# Level 63, Hecke tests at 2

Based on [the level 63 handoff](codex-level63-handoff.md) at `5482953`.
The four level-63 trace tests and modularity conclusions passed a focused
joint Lean replay. Families A and B have trace at least 30. The traces
for C and D are exactly 33 and 45, respectively. All four values exceed
the strict threshold 9. The global list still contains these jobs pending
integration.

## Families A and B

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
and definitional equality of the specialized formulas.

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

## Modularity and integration

[SectionEightEisen63Modular](../companions/gonality/SectionEightEisen63Modular.lean)
imports `SectionEightEisen63Norm`, `CheckScanCriterion` and `CheckEightScan`.
For A and B, `lower` applies `Scan.trace_comparison` to `norm_trace`.
The proof checks the factorization 3² · 7 and membership in the level-63
enumeration with the trivial character bound 0. The theorem
`Kernel.passes_of_mem` gives the genus and CM inequalities without a
global count. Since 30 exceeds (2 + 1)², the first branch of
`modularityCriterion_analytic` and `modularityCriterion` applies.

[Joint.lean](../certificates/eighttrace/level63work/Joint.lean) imports this
module, the two result modules for C and D and `SectionEightEisenReduction`.
With `G = maskSub _ valid`, the checked conclusions are

| Declaration | Conclusion |
| --- | --- |
| `trace_bound` for A and B | `(30 : ℝ) ≤ fullTrace G 2 (by decide)` |
| `trace_eq` for C | `fullTrace G 2 (by decide) = 33` |
| `trace_eq` for D | `fullTrace G 2 (by decide) = 45` |
| `modular_analytic` | `∀ u : Analytic.Aut (gammaDelta 63 G), Analytic.IsModular u` |
| `modular_fourier` | `∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (a : xHFunctionFieldBar 63 G ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar 63 G), IsFourierModular 63 G ι a` |
| `trace_test` | `TraceTest job valid` |
| `modular` | `both 63 G` |

The integrator can add the following four jobs to `eisenJobs` and use the
corresponding `trace_test` proofs under `Paper60.OggPort.Scan.Eisen`.

| Namespace | Job |
| --- | --- |
| `Level63A` | `((63,4940450165656914210,12),2)` |
| `Level63B` | `((63,7530159320894341398,12),2)` |
| `Level63C` | `((63,4648851728191463682,12),2)` |
| `Level63D` | `((63,4656810113138033922,12),2)` |

Each `job` proves membership in `traceJobs`. Move the four `residual`
checks out of the replay at that point. They certify membership in the
pre-integration list. The scan, public counts, CSV files and manifest
are unchanged here.

### Joint verification

The local replay used the pinned FLT and Tau Ceti sources together.
All 6,577 required FLT modules were built or current. To avoid the cost
of unrelated levels, the replay used the two classical prefixes above and
the private sources produced by
[joint_focus.py](../certificates/eighttrace/level63work/joint_focus.py).
This includes the original job definitions, `both`, `TraceTest` and the
proofs used to form the tests. It omits unrelated results such as the
scan above level 200. No additional hypotheses were introduced. The
private sources can be inspected with
`python3 -B certificates/eighttrace/level63work/joint_focus.py "$(mktemp -d)"`.
Keep these files and objects separate from the complete companion build.

The focused joint run passed the `compat.py --joint` checks. Independent
kernel replay with `leanchecker -v` passed for `SectionEightEisen63Modular`,
the mixed constants and cusp criterion, the mixed boundary and trace
modules, both new result modules and `Joint`. The [combined audit](../certificates/eighttrace/level63work/Endpoints.lean)
checked 128 axiom reports, each using a subset of `propext`,
`Classical.choice` and `Quot.sound`. The `modular` declarations
each use exactly these three. The run did not rebuild the full project.

On this host the large imports reached the Linux limit on memory
mappings. A local allocation shim made Lean use its built-in read and
relocate fallback for some object files. This changed how the files
were loaded and left the kernel and source files unchanged.

For integration of the checked families, follow the [joint setup](2026-12-17-eisenstein.md#verification)
with the complete companion modules and the ten A and B numerical objects in
`$out`. From `lean/` run

```bash
set -eu
work=certificates/eighttrace/level63work
joint63=$(mktemp -d)
export LEAN_PATH="$joint63:$out:$LEAN_PATH"
for suffix in Mixed MixedMasks Fiber C D CBoundary DBoundary \
              CCoefficients DCoefficients COperators DOperators; do
  m=SectionEightEisen63$suffix
  lean -j1 -s65536 -R companions/gonality -o "$joint63/$m.olean" "companions/gonality/$m.lean"
done
for m in SectionEightEisen63Norm SectionEightEisen63Modular SectionEightEisenExact \
         SectionEightEisen63Constants SectionEightEisen63Cusp SectionEightEisen63MixedBoundary \
         SectionEightEisen63MixedTrace SectionEightEisen63CResult SectionEightEisen63DResult; do
  lean -j2 -s65536 -R companions/gonality -o "$joint63/$m.olean" "companions/gonality/$m.lean"
done
python3 -B "$work/compat.py" --joint > "$joint63/JointCompat.lean"
lean -j1 -s65536 "$joint63/JointCompat.lean"
lean -j2 -s65536 -R "$work" -o "$joint63/Joint.olean" "$work/Joint.lean"
lean -j2 -s65536 "$work/Endpoints.lean"
leanchecker -v SectionEightEisen63Modular
leanchecker -v SectionEightEisen63CResult
leanchecker -v SectionEightEisen63DResult
leanchecker -v Joint
```

## Mixed products for the other two masks

[The mixed product search](../certificates/eighttrace/level63work/mixed.py)
allows the second index to have gcd 7 with 63. Keep the first index a unit.
Lean has checked the matrices, orbit data and cuspidality of all 30 forms.
All 2,910 coefficients and both operator identities for each form are checked.

| Family | Mask | Generator | Dimension | Minor multiplier | Matrix trace |
| --- | --- | ---: | ---: | ---: | ---: |
| C | `0x40840a0420502102` | 13 | 13 | 206388 | 33 |
| D | `0x40a05020040a0502` | 10 | 17 | 63504 | 45 |

From `lean/` run `sage -python -B certificates/eighttrace/level63work/mixed.py`.
Use `--check` to regenerate the two tables and compare them byte for byte
with the Lean files. This check passed. Append one hexadecimal mask in
place of `--check` to print the 180 pairs, weights, coefficients
through degree 96 and matrices. Both runs checked the minor and the
operator identities through degree 48. The characteristic polynomials
of T₂ and ⟨2⟩⁻¹ T₂² agreed with an independent computation on the plus
part of the cuspidal modular symbols in Sage.

### Mixed boundary criterion

The namespaces `Level63C` and `Level63D` correspond to the rows above,
in order. [C](../companions/gonality/SectionEightEisen63C.lean) and
[D](../companions/gonality/SectionEightEisen63D.lean) check each pivot
identity, the matrix traces and the six-element orbits, including the
pairing by multiplication by 55. The [mask checks](../companions/gonality/SectionEightEisen63MixedMasks.lean)
include the order 12 and Sturm bound 48 for each subgroup.

[MixedCusp.quad_cusp](../companions/gonality/SectionEightEisen63Cusp.lean)
proves that `MixedCusp.Boundary e w` implies
`quad e w ∈ cuspFormSubmodule _ _`. For a unit lower-left entry, the
[constant term calculation](../companions/gonality/SectionEightEisen63Constants.lean)
uses the sum of the signed coefficients over each fiber of multiplication
by the second index. [Mixed63.fiber](../companions/gonality/SectionEightEisen63Fiber.lean)
verifies the lookup formula for those sums, including the nonunit indices.

If the lower-left residue is a nonunit and does not divide the second
index, only the beta sum contributes. In the remaining case the residue
divides 56. Both generators cube to 55 modulo 63. Pairing opposite
positions of the six-element orbit fixes the second index and negates
the first beta sum by a change of variables. This cancels the extra
term without having to compute it.

From `lean/`, use the numerical environment above to compile
`SectionEightEisen63` followed by each suffix `Mixed`, `MixedMasks`, `Fiber`,
`C`, `D`. In the classical environment with the numerical objects on
`LEAN_PATH`, compile the suffixes `Constants` and `Cusp`. All reported
axioms are among `propext`, `Classical.choice` and `Quot.sound`.

[CBoundary](../companions/gonality/SectionEightEisen63CBoundary.lean)
and [DBoundary](../companions/gonality/SectionEightEisen63DBoundary.lean)
check both integer identities for every row and every residue with
`decide +kernel`. Compile these two numerical modules and then
[MixedBoundary](../companions/gonality/SectionEightEisen63MixedBoundary.lean)
in the classical environment. The resulting `Level63C.cuspidal` and
`Level63D.cuspidal` have no boundary hypotheses. They prove membership
of `quad e (w i)` in the weight-two cusp submodule for Γ₁(63) for every
`i : Fin 13` and `i : Fin 17`, respectively.

### Dimensions and trace comparison

[SectionEightEisen63MixedTrace](../companions/gonality/SectionEightEisen63MixedTrace.lean)
uses `SectionEightEisenExact` in the joint environment. The two
`rank` theorems identify the complex dimensions as 13 and 17 via
`Eisen.dimension` and `Kernel.genusB_eq`. The two `invariant` theorems
give invariance under the respective subgroups, and `mem_rows` verifies
membership in the level-63 CM enumeration.

The theorem `mixed_trace63` converts a certificate of a basis and the
two operator matrices into an equality for `normTrace63`. It uses
`matrix_trace_exact`. The hypotheses include the mixed cusp identities,
the Fourier coefficients through 96, the integral pivot identity and
the two operator identities through 48. All seven axiom reports in
this module use only the three standard axioms.

### Fourier expansions

[CCoefficients](../companions/gonality/SectionEightEisen63CCoefficients.lean)
and [DCoefficients](../companions/gonality/SectionEightEisen63DCoefficients.lean)
prove `Mixed63.jet e (w i) n = q i n` for every basis index and every
`n : Fin 97`. This includes the constant terms and the even indices needed
by T₂ through degree 48. Both `expanded` declarations use only the three
standard axioms. The largest of the two serial kernel checks used about
13 GiB of resident memory on the original run.

### Exact traces for C and D

[COperators](../companions/gonality/SectionEightEisen63COperators.lean)
and [DOperators](../companions/gonality/SectionEightEisen63DOperators.lean)
verify the Hecke and inverse diamond identities for all thirty forms
through degree 48. [CResult](../companions/gonality/SectionEightEisen63CResult.lean)
and [DResult](../companions/gonality/SectionEightEisen63DResult.lean) apply
`mixed_trace63` to obtain the exact real traces. In both namespaces
`strict_trace` also gives vanishing of the imaginary part. The identity
`Scan.trace_comparison` gives the corresponding equality `trace_eq` for
`fullTrace`. The declarations `modular_analytic` and `modular_fourier`
then use the same level-63 criterion as for A and B.
