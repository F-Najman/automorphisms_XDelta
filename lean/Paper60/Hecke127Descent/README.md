# Frobenius squared at level 63 from the cubic Hecke relation

15 December 2026 · branch `claude/paper60-hecke127` · Lean 4.37.0-rc1 · Claude Opus 5.5 · stage 1 of
`paper60-opus-after-diamond.md`

`diamond_central_of_frobenius` in [Hecke127Diamond/Apply.lean](../Hecke127Diamond/Apply.lean) assumed that F is
semisimple and has the full degree-18 characteristic polynomial. Both assumptions are removed here. Everything is in
`Paper60.Level63.Hecke127Descent`, and the final import is [Result.lean](Result.lean).

| Declaration | Statement |
|---|---|
| `aeval_sextic_eq_zero` | If `Commute F H`, F² − HF + 127 = 0 and H(H − 8)(H + 16) = 0, then the separable sextic `HeckeAt127.sextic` annihilates F. This is the computation inside `semisimple_of_hecke127`, stated as a lemma of its own. |
| `aeval_frobeniusPolynomial_eq` | the sextic divides `Level63Frobenius.frobeniusPolynomial`, evaluated at any element |
| `aeval_frobeniusPolynomial_of_hasEigenvalue` | every eigenvalue of F is a root of `frobeniusPolynomial` (via `Module.End.aeval_apply_of_mem_apply_eq_smul`) |
| `injective_of_hecke127` | F is injective (`root_ne_zero`) |
| `eigenvalueRatioBound_of_hecke127` | `Frobenius.EigenvalueRatioBound F 2` (`rootOfUnity_ratio_sq_eq_one`) |
| `square_of_hecke127` | the handoff's `SquareGoal`: σ²(g) = g for every g in a finite group acting faithfully and Frobenius-equivariantly |
| `diamond_central_of_hecke127` | `∀ g, Commute g δ` from the diamond identity, as in `Apply.lean` |
| `square_of_hecke127_quadratic` | `SquareGoal` with H(H − 8) = 0 in place of the cubic |
| `quadratic_T0` | `T0 * (T0 - 8) = 0` for the actual Hecke operator at 127 on S₂(Γ₀(63)), via `basis0` and `pullback_T0` |

`square_of_hecke127` and `diamond_central_of_hecke127` take neither `hss` nor `hP` as hypotheses. Semisimplicity comes
from `semisimple_of_hecke127`. The descent uses `Paper60.Frobenius.iterate_eq_of_finite` with d = 2.

**Remaining inputs.** The Tate-module realization of F, H, ρ and σ (Eichler–Shimura, faithfulness, equivariance) and the
transfer of the Hecke relations to the Tate module remain with Codex.

**Verification.**
- `lake build Paper60.Hecke127Descent.Result` succeeds.
- `SquareGoal`, copied verbatim, is closed at two universe assignments.
- `#print axioms` in a fresh process is clean for all endpoints, using only `propext`, `Classical.choice` and
  `Quot.sound`.
- `lake env leanchecker` passes on the three modules.
