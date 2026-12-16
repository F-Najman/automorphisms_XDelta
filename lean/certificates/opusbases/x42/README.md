# X₀(42): canonical-net route to the full group (work in progress)

Target: `X0Batch.Full 42 5 8`. It would close §8(a) level 42 and, through
`table1_row18_genus_full_aut_of_base` in the FLT companion, Table 1 index 18. The same route
applies to X₀(56), which also has genus five and is not trigonal (Hasegawa–Shimura). It is the
genus-five argument of `Paper60/Row33` (Table 1 index 11) on Γ₀(42).

## Checked so far

[`X42/Data.lean`](../../../Paper60/OpusBases/X42/Data.lean) builds. It contains Euler certificates
for five weight-two eta quotients on Γ₀(42), the Atkin–Lehner eigenforms, their fifteen products
below the weight-four Sturm length 33, and kernel checks of the three relations below. There are no
open hypotheses in it.

| | η-exponents at 1, 2, 3, 6, 7, 14, 21, 42 |
|---|---|
| e₀ = E₂ | −1, 2, 1, 0, 2, −1, 0, 1 |
| e₁ = E₃ | −1, 2, 2, −1, −1, 2, 2, −1 |
| e₂ = E₄ | 0, 0, 1, 1, 0, 0, 1, 1 (= f₁₄(3τ)) |
| e₃ = E₈ | 1, 1, 0, 0, 1, 1, 0, 0 (= f₁₄(τ)) |
| e₄ = E₉ | 2, −1, −1, 2, 2, −1, −1, 2 |

Eigenbasis: y₀ = e₁ − e₄ (the newform 42a), y₁ = e₃ + 3e₂, y₂ = e₃ − 3e₂ (f₁₄(τ) ± 3f₁₄(3τ)),
y₃ = e₁ + e₄ and y₄ = −4e₀ + e₁ + 6e₂ − e₄ (f₂₁(τ) ± 2f₂₁(2τ)).
The twelve products modulo the quadrics are independent (rank 12 of 15), and the canonical
model is cut out by

* q₁ = 3y₀² − 7y₁² + y₂² + 3y₄²,
* q₂ = y₀y₄ − y₁y₂,
* q₃ = −3y₀² − y₁² + y₂² + 3y₃².

## Not yet checked

`forms.py` also writes `X42/Forms.lean` (cusp forms, coefficient tables, the relations by the
Sturm bound). That file does not build yet and is not committed. Its errors are mechanical: import
`Paper60.X0Batch.Genera` for `gammaDelta_top`, rewrite the `Tab` linearity steps (the `E i`
patterns), and replace `ModularForm.mul_coe` by evaluation lemmas proved by `rfl`.

## Plan, with the mathematics already computed (Sage, UNVERIFIED in Lean)

1. **Coordinates.** rᵢ = yᵢ/f₀ with f₀ = e₂ = η(3τ)η(6τ)η(21τ)η(42τ). Its cusp orders are 1, 1, 3,
   3, 1, 1, 3, 3 at the cusps with denominators 1, 2, 3, 6, 7, 14, 21, 42. So the rᵢ lie in L(D) with
   D = 2(c₃ + c₆ + c₂₁ + c₄₂) of degree 8. No eta quotient has order 2 at every cusp: the order map
   is invertible and the solution has exponents ½. The normalization is r₁ − r₂ = 6, which replaces
   `x 1 = 1` in Row 33's `faithful`. The cusp orders come from
   `OpusFour.Row15.DimensionX.etaQuotient_slash_qExpansion_order_mul`, with multiplicity one.
2. **Reused machinery.** `Row30.canonical_action` (generic), and Row 33's `faithful`,
   `net_transport` and `quad_complete` with this net.
3. **Discriminant.** With integral Hessians H₁ = diag(3, −7, 1, 0, 3), H₂ = y₀y₄ − y₁y₂ doubled
   and H₃ = diag(−3, −1, 1, 3, 0), det(aH₁ + bH₂ + cH₃) = 3c·(9a² − 9ac − b²)·(−(7a + c)(a + c) − b²).
   The projective stabilizer is {1, diag(1, −1, 1)}.
   * The line c = 0 is preserved: on it one of the three transformed factors vanishes. A
     transformed smooth conic cannot contain the line, because its matrix would have a zero 2 × 2
     block and determinant zero.
   * Once the line is fixed, the Gröbner basis of the coefficient equations, with z = det⁻¹,
     contains q, u, r, v, p − w and s² − w², so B ∝ diag(1, ±1, 1).
4. **Kernel.** An isometry of the net preserves H₁ + 2H₃ = diag(−3, −9, 3, 6, 3) and H₁. It
   therefore commutes with (H₁ + 2H₃)⁻¹H₁ = diag(−1, 7/9, 1/3, 0, 1), which has distinct
   eigenvalues, so it is diagonal. Its signs satisfy s₀ = s₄ and s₁ = s₂, which leaves four
   elements modulo ±1.
5. **Bound and conclusion.** 2 · 4 = 8 = `X0Batch.modular42` gives `X0Batch.Full 42 5 8`.

The Sage computations behind steps 1–4 (the quadrics, the discriminant factorization and the
stabilizer Gröbner basis) are exploratory. They are not part of the checked artifacts. `forms.py`
reproduces the relations and checks them in Python before writing Lean.
