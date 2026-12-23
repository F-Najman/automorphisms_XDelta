# The Hecke operator at 127 on the level-63 curve

15 December 2026 · branch `claude/paper60-hecke127` from `2eff455` · Lean 4.37.0-rc1, Mathlib `31ce06eaadf4`, Tau Ceti `0f7badd622bd` · Claude Opus 5.5

For Δ₆₃ = ⟨−1, 37, 59⟩ let `T` be the genuine weight-two Hecke operator at 127 on the cusp forms of the genus-nine curve
X_Δ₆₃(63) ([definition](../../../Paper60/Level63HeckeAt127.lean)). `cuspBasis` is the echelon basis of the nine-dimensional
space built from the seven eta quotients `etaCuspForm i` and two residue-class projections of `etaCuspForm 0`
([basis](../../../Paper60/Level63HeckeAt127Matrix.lean)). Its coordinates are the Fourier coefficients at the pivots
1, 2, 3, 4, 5, 7, 8, 10, 14. [Result.lean](../../../Paper60/Hecke127Work/Result.lean) proves, in
namespace `Paper60.Level63.HeckeAt127` and without hypotheses:

| Declaration | Statement |
|---|---|
| `eta_samples` | For all `i : Fin 7`, `j : Fin 9`: `(qExpansion 1 (etaCuspForm i)).coeff (sampleIndex j) = etaSamples i j` |
| `toMatrix_T_eq` | `LinearMap.toMatrix cuspBasis cuspBasis T = heckeMatrix.map (Int.castRingHom ℂ)` |
| `charpoly_T` | `(LinearMap.toMatrix cuspBasis cuspBasis T).charpoly = X³(X − 8)²(X + 16)⁴` |
| `T_charpoly` | `T.charpoly = X³(X − 8)²(X + 16)⁴` |
| `cubic_T` | `T * (T - 8) * (T + 16) = 0` in `Module.End ℂ S` |
| `heckeMatrix_cubic` | the same cubic for the integral matrix ([MatrixCubic](../../../Paper60/Hecke127Work/MatrixCubic.lean)) |
| `semisimple_of_hecke127` | for commuting `F H : Module.End K V`, char K = 0, `F² − HF + 127 = 0` and `H(H − 8)(H + 16) = 0` imply `F.IsSemisimple` ([Semisimple](../../../Paper60/Hecke127Work/Semisimple.lean)) |

## Fourier coefficients

All 63 entries of `etaSamples` are certified uniformly, including the 15 that `eta_sample_of_not_dvd` already gave by the
residue-class argument. For each eta quotient, [generate.py](generate.py) replays the Euler product of
`etaEulerSeries 63 (etaExponent i) (etaOrderAtInfinity i)` in the order of `Paper60.SectionSeven.Residual.stepsFor` with
divisors `[1, 3, 7, 9, 21, 63]`, through inclusive precision 1778 = 127·14. `Row<i>.lean` contains every intermediate jet,
packed with `decode`, and one kernel check per Euler step over all 1779 coefficients. A multiplication is checked forward.
A division is checked by multiplying the proposed quotient by the Euler factor and recovering the input. Rows 0 and 2 have
negative exponents (η₁⁻¹, η₉⁻¹ and η₇⁻¹, η₆₃⁻¹).

| Row | Euler steps | Divisions | Build time |
|---:|---:|---:|---:|
| 0 | 8 | 2 | 234 s |
| 1 | 4 | 0 | 100 s |
| 2 | 8 | 2 | 188 s |
| 3 | 4 | 0 | 92 s |
| 4 | 4 | 0 | 93 s |
| 5 | 4 | 0 | 97 s |
| 6 | 4 | 0 | 115 s |

`Paper60.SectionSeven.Residual.etaCoeff_of_stages` turns the checks into the integer coefficients of the Euler series. The
transfer to the complex cusp form uses `Paper60.Level63.etaCuspForm_qExpansion_eq_etaEulerSeries` and
`PowerSeries.coeff_map`. A final kernel check compares the nine sampled coefficients with `etaSamples`. The generator also
asserts agreement with [verify_hecke_eta.py](../verify_hecke_eta.py), but no Lean hypothesis depends on Python.

## Matrix, characteristic polynomial and cubic

`toMatrix_T_eq` and `charpoly_T` apply the existing `toMatrix_T_of_eta_samples` and `charpoly_T_of_eta_samples` to
`eta_samples`. The characteristic polynomial has repeated roots, so Cayley–Hamilton gives only a degree-nine relation.
`heckeMatrix_cubic` checks A(A − 8)(A + 16) = 0 entrywise in the kernel. `cubic_T` casts it to ℂ and transports it
through the algebra isomorphism `LinearMap.toMatrixAlgEquiv cuspBasis`.

## Conditional semisimplicity

From F² + 127 = HF one gets F² − sF + 127 = (H − s)F for s = 0, 8, −16. Using the commutation, the product of the three
factors is H(H − 8)(H + 16)F³ = 0. The sextic (X² + 127)(X² − 8X + 127)(X² + 16X + 127) is separable in characteristic zero
by an integral Bézout identity a·p + b·p′ = 2¹⁴·3⁴·7·37·127⁴, computed by Sage `xgcd` and checked by `ring`.
`Module.End.isSemisimple_of_squarefree_aeval_eq_zero` finishes the proof. Finite-dimensionality is not needed.

Applying this to the actual Frobenius on the Tate module requires the Eichler–Shimura relation F² − T₁₂₇F + 127 = 0 there,
the transfer of `cubic_T` to the Hecke action on the Tate module, and the commutation. These are not proved here; they
remain with the Tate-module comparison.

## Replay

From `lean/`:

```bash
export PATH="$HOME/.elan/bin:$PATH"
python3 -B certificates/level63/hecke127/generate.py   # rewrites Row0–Row6 identically
git diff --exit-code Paper60/Hecke127Work
lake build Paper60.Hecke127Work.Result
lake env lean -j2 -s65536 --stdin <<'LEAN'
import Paper60.Hecke127Work.Result
open Paper60.Level63.HeckeAt127
#print axioms eta_samples
#print axioms toMatrix_T_eq
#print axioms charpoly_T
#print axioms T_charpoly
#print axioms cubic_T
#print axioms heckeMatrix_cubic
#print axioms semisimple_of_hecke127
LEAN
```

## Verification

On Mordell, 15 December 2026, using the build cache copied from `codex/paper60-specialization` at `2eff455`:

- The handoff's prechecks pass: `verify_hecke_eta.py` reproduces the 63 coefficients, and the three base modules build from
  cache.
- `lake build Paper60.Hecke127Work.Result` succeeds. The rows were built under 90 GB and 120 GB caps, at most 13 GB
  resident per row. No Tau Ceti module was rebuilt.
- In a fresh process, `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for `eta_samples`,
  `toMatrix_T_eq`, `charpoly_T`, `T_charpoly`, `cubic_T`, `heckeMatrix_cubic`, `semisimple_of_hecke127` and
  `sextic_separable`.
- The handoff's `SampleGoal`, `CubicGoal` and `SemisimpleGoal`, copied verbatim, are closed by these theorems with the
  handoff's imports `Level63HeckeAt127Vanishing`, `ResidualPackedEta` and `Level63FrobeniusDescent` loaded alongside. The
  two `example`s for the matrix and characteristic polynomial also elaborate. Those axiom reports are clean as well.
- `lake env leanchecker` replays each of the ten new modules separately, under a 120 GB cap. Each takes 6–230 s and
  at most 11.3 GB. Running all ten in one call exceeded a 60 GB cap.
- The new files contain no `sorry`, `admit`, `native_decide`, axioms or `implemented_by`. Rerunning the generator
  reproduces `Row0`–`Row6` byte for byte.

The logs are in `logs/`, which is not tracked (`*.log` is ignored).

## Scope

The integer matrix, the characteristic polynomial and the cubic concern the complex cusp space S₂(Γ_Δ₆₃). The handoff
for Proposition 9.1 also needs Eichler–Shimura on the Tate module, the transfer of the cubic to the Tate module, the
commutation of the curve automorphisms with Frobenius, and the finite-field model. All of these are left to the
Tate-module comparison. `Paper60.lean`, `Audit.lean`, `MANIFEST.sha256` and the status pages are unchanged; integrating
them is left to the integrator.
