# The level-63 diamond from the Hecke operator at 127

15 December 2026 · branch `claude/paper60-hecke127`, on top of the first Hecke assignment (`ef09528`) · Lean 4.37.0-rc1,
Mathlib `31ce06eaadf4`, Tau Ceti `0f7badd622bd` · Claude Opus 5.5

S is the nine-dimensional space of weight-two cusp forms on Γ_Δ₆₃, Δ₆₃ = ⟨−1, 37, 59⟩, with `cuspBasis`. T is the
genuine Hecke operator at 127 on it. All declarations below are in `Paper60.Level63.Hecke127Diamond`, and the final
import is [Result.lean](Result.lean). Every endpoint depends only on `propext`, `Classical.choice` and `Quot.sound`.

## 1–2. The diamond operator and its expression through T²

| Declaration | Statement | File |
|---|---|---|
| `diamond_as_hecke_square` | 24576(1 − `diamondIntegral`) = A²(A² − 64) for A = `heckeMatrix` (the certificate supplied in the handoff) | [Matrix](Matrix.lean) |
| `D` | `(LinearMap.toMatrixAlgEquiv cuspBasis).symm diamondMatrix` | [Operator](Operator.lean) |
| `toMatrix_D` | `LinearMap.toMatrix cuspBasis cuspBasis D = diamondMatrix` | Operator |
| `coordinate_slash` | `coordinate j ∣[2] diamondSL = ∑ i, diamondIntegral i j • coordinate i` | Operator |
| `D_slash` | `∀ f : S, ⇑(D f) = ⇑f ∣[2] diamondSL` | Operator |
| `hecke_square_diamond` | `(24576 : ℂ) • (1 - D) = T ^ 2 * (T ^ 2 - 64)` | Operator |

`coordinate_slash` uses `DeckCentral.candidate_slash` and the finite identity
∑ᵢ `diamondIntegral i j * basisNumerator i k` = `basisNumerator j k * candSign k`. That identity is private in
`Level63DeckCentral` (`diamond_basis_integral`), so it is rechecked here by `decide +kernel`. Column j of the matrix
gives the image of basis vector j, so `D (cuspBasis j) = ∑ i, diamondMatrix i j • cuspBasis i` and there is no transpose.
`D_slash` follows on the basis by linearity.

`hecke_square_diamond` casts the integral certificate to ℂ and uses `toMatrix_T_eq` from
[the first assignment](../Hecke127Work/Result.lean), which has no sample hypothesis. It does not recompute any Fourier
coefficient. It then applies injectivity of `LinearMap.toMatrixAlgEquiv cuspBasis`.

## 3. Commutation with the diamond from commutation with F²

[Abstract](Abstract.lean) imports only Mathlib.

- `commute_of_commute_frobenius_sq`: in any algebra over a field of characteristic zero, if F is a unit,
  `Commute F H`, `F ^ 2 - H * F + 127 = 0`, `(24576 : K) • (1 - D) = H ^ 2 * (H ^ 2 - 64)` and `Commute u (F ^ 2)`,
  then `Commute u D`. The element u need not commute with F.
- `commute_diamond_of_commute_frobenius_sq` is the same statement for `Module.End K V`, the handoff's `CommuteGoal`.

## 4. Application to the Frobenius calculation

[Apply](Apply.lean) contains two results.

- `commute_frobenius_sq_of_equivariant` shows that `F * ρ g = ρ (σ g) * F` together with σ²(g) = g gives
  `Commute (ρ g) (F ^ 2)`.
- `diamond_central_of_frobenius` takes the hypotheses of `Level63Frobenius.square_fixes_of_charpoly`:
  - F is semisimple;
  - F has characteristic polynomial `frobeniusPolynomial`;
  - ρ is faithful;
  - F is σ-equivariant.

  It also takes `Commute F H`, the relation F² − HF + 127 = 0, and 24576(1 − ρ δ) = H²(H² − 64). From these it proves
  `∀ g, Commute g δ`. F is a unit because 0 is not a root of the Frobenius polynomial.

**Remaining inputs.** All Tate-module hypotheses of `diamond_central_of_frobenius` are explicit and unproved here:
- semisimplicity of F and its characteristic polynomial;
- the faithful, Frobenius-equivariant action of the automorphism group of the special fibre;
- Eichler–Shimura for the Hecke operator H on the Tate module;
- the identity expressing the diamond through H².

`hecke_square_diamond` proves the last identity only on the complex cusp space. Transferring it to the Tate module of the
special fibre is a separate comparison, owned by Codex.

## Further target: the two eigenspaces

[Eigenspaces](Eigenspaces.lean) gives a fresh kernel check of nine integral common eigenvectors, the columns of
`eigenMatrix`. It checks that `heckeMatrix * eigenMatrix = eigenMatrix * diagonal heckeEigenvalue`, the same relation
for `diamondIntegral` with eigenvalues ±1, and that `eigenMatrix * eigenInverse = 4`. The handoff's determinant −128
is not needed. `eigenBasis` is the resulting basis of S, with `T_eigenBasis` and `D_eigenBasis`.

| Declaration | Statement |
|---|---|
| `commute_T_D` | `Commute T D`, from `hecke_square_diamond` |
| `plusSpace`, `minusSpace` | `Module.End.eigenspace D 1` and `Module.End.eigenspace D (-1)` |
| `isCompl_plusSpace_minusSpace` | the two eigenspaces are complementary |
| `finrank_plusSpace`, `finrank_minusSpace` | dimensions 5 and 4 |
| `T_mapsTo_plusSpace`, `T_mapsTo_minusSpace` | T preserves both |
| `charpoly_Tplus` | `(T.restrict _ : plusSpace).charpoly = X ^ 3 * (X - 8) ^ 2` |
| `charpoly_Tminus` | `(T.restrict _ : minusSpace).charpoly = (X + 16) ^ 4` |

**Identification of the +1 space** ([Pullback](Pullback.lean)). `mem_gammaDelta_or_diamond` shows that every element of
Γ₀(63) lies in Γ_Δ₆₃ or in `diamondSL · Γ_Δ₆₃`. It uses `delta63_index = 2` and `diamondSL_not_mem`.
`plusSpace_eq_range_pullback` proves that `plusSpace` is the image of the restriction map
`pullback : CuspForm (Γ₀(63)) 2 →ₗ[ℂ] S`, which is injective. Hence `finrank_S0 : finrank ℂ S0 = 5`.

**Hecke compatibility on the pullback: proved** ([HeckeGamma0](HeckeGamma0.lean)). `T0` is the Hecke operator at 127 on
S₂(Γ₀(63)). It is built exactly as `T` is: Tau Ceti's `heckeTCuspNat 2 127` on S₂(Γ₁(63)), restricted to the forms fixed
by every diamond operator, which are the restrictions from Γ₀(63). `coeff_T0_full` gives its Fourier coefficients.

| Declaration | Statement |
|---|---|
| `pullback_T0` | `pullback (T0 f) = T (pullback f)`, proved by comparing coefficients at the nine pivots |
| `pullbackEquiv_T0` | under `pullbackEquiv : S0 ≃ₗ[ℂ] plusSpace`, `T0` is the restriction of `T` |
| `charpoly_T0` | `T0.charpoly = X ^ 3 * (X - 8) ^ 2` |

Sage agrees independently: `CuspForms(Gamma0(63), 2)` has dimension 5 and T₁₂₇ has characteristic polynomial
(x − 8)²x³. This is a consistency check, not a Lean input. `T0` has not been compared with Tau Ceti's Γ₀ Hecke-ring
operator `heckeSlashGamma0CuspFormEnd`. The −1 space has not been identified with a space of forms with character.

## Verification

From `lean/`:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build Paper60.Hecke127Diamond.Result
lake env lean -j2 -s65536 --stdin <<'LEAN'
import Paper60.Hecke127Diamond.Result
open Paper60.Level63.Hecke127Diamond
#print axioms diamond_as_hecke_square
#print axioms toMatrix_D
#print axioms D_slash
#print axioms hecke_square_diamond
#print axioms commute_diamond_of_commute_frobenius_sq
#print axioms diamond_central_of_frobenius
#print axioms isCompl_plusSpace_minusSpace
#print axioms charpoly_Tplus
#print axioms charpoly_Tminus
#print axioms plusSpace_eq_range_pullback
#print axioms pullback_T0
#print axioms charpoly_T0
LEAN
```

On Mordell, 15 December 2026, the following checks passed:

- The Lake build succeeded in 12 s from the cache. No Tau Ceti module was rebuilt.
- In a fresh process, `#check` and `#print axioms` on 23 endpoints show only the three standard axioms.
- The handoff's `SlashGoal D`, `MatrixGoal D`, `OperatorGoal D` and `CommuteGoal` were copied verbatim and closed, at
  universe levels (0, 0) and (1, 2), with the handoff's imports `Level63HeckeAt127Vanishing` and `Level63DeckCentral`
  loaded.
- `lake env leanchecker` replays each of the eight modules separately, each in under 8 s and 4.2 GB.
- The files contain no `sorry`, `admit`, `native_decide`, axioms or `implemented_by`. Every finite check uses
  `decide +kernel` or `decide`.
- `Paper60.lean`, `Audit.lean`, the manifests, the manuscript and the FLT companion are unchanged.
