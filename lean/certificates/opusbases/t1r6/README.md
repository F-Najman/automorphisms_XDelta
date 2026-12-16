# Table 1 row 6: canonical coordinates on X_Δ(28), Δ = {±1, ±13}

17 December 2026 · branch `claude/paper60-x81` · Claude Code subagent (Claude Fable 5.2)

Lean: [`Paper60/OpusBases/T1R6/`](../../../Paper60/OpusBases/T1R6/Sections.lean), endpoints in
`Paper60.OpusBases.T1R6` (`Sections.lean`): `poles`, `poles_nonneg`, `poles_degree`, `r`, `r_mem`,
`r_independent`, `products_r_independent`, `r_quad`, `r_cubic`, `r_one`.

## Data (`forms.py`)

`python3 -I -B certificates/opusbases/t1r6/forms.py` (from `lean/`) writes `T1R6/Data.lean` and
`T1R6/RankData.lean`. A rerun reproduces them byte for byte (checked by SHA-256). It prints
`ok [1, 2, 3, 5] [2, 3, 4, 5, 6, 7, 8, 10, 12] 3 9` (sample columns and determinants).

* Eta quotients (exponents at 1, 2, 4, 7, 14, 28): `e₀ = η₁η₂η₇η₁₄`, `e₁ = η₂η₄η₁₄η₂₈`.
* Weight-one Eisenstein series `E_{j,t}(τ) = 14·E₁^{1,χʲ}(tτ)`, `χ` the character of conductor 7
  with `χ(3) = ζ₆ = 1 + ω`, coefficients in `ℤ[ω]` as pairs `(a, b) = a + bω`.
  `C = E₃,₁ − 3E₃,₂ + 2E₃,₄`, `G₁ = E₅,₁ + 2(1+ω)E₅,₄`, `G₂ = E₁,₁ − 2ωE₁,₄`.
* Coordinates `x₀ = e₀ + e₁`, `x₁ = e₁`, `x₂ = g = C·G₁/196 = q − (1+ω)q³ + 3ωq⁵ + …`,
  `x₃ = ḡ = C·G₂/196`. The generator asserts divisibility by 196, `ḡ = conj(g)` and the leading
  coefficients.
* Relations, checked to precision 73: the quadric `x₂x₃ = x₀² + 3x₁²` (Sturm bound 49 for weight 4,
  index 144) and the cubic `x₀³ − 9x₀x₁² + (1+3ω)x₂³ − (2+3ω)x₃³ = 0` (Sturm bound 73 for weight 6).
  `−(2+3ω) = 1+3ω̄` and `(1+3ω)(1+3ω̄) = 7`.
* Independence certificates over `ℚ(ω)` for the four forms and for nine products (all monomials of
  degree two except `x₂x₃`).

## Lean modules

* `Eis.lean`: the `E_{j,t}` as forms on `Γ₁(28)`, their coefficients, and
  `E|γ = sgn(γ)·E` for `γ ∈ Γ_Δ(28)` and odd `j`.
* `Forms.lean`: `x₀, …, x₃` as modular forms on `Γ_Δ(28)`; the two relations by the Sturm bound;
  independence of the forms and of the nine products.
* `Cusp.lean`: `g` and `ḡ` are cusp forms. For `s ∈ SL₂(ℤ)` and `Fᵢ = xᵢ|s`, the relations give
  `F₂F₃ = A` and `cF₂³ + c'F₃³ = B` with `A, B → 0`; then `(cF₂³ − c'F₃³)² = B² − 4cc'A³ → 0`,
  so `F₂³ → 0` and `F₃³ → 0`.
* `Poles.lean`: denominator `x₁`. Ligozat orders at the cusps of `X₀(28)` with denominator
  `d = 1, 2, 4, 7, 14, 28`: `1, 1, 2, 1, 1, 2`. The cover is unramified at the cusps
  (`NearHurwitzWork.L28.cusp_stabilizer_le`), each cusp has three preimages
  (`NearHurwitzWork.L28.cuspFiber_card`), so `x₁` has order 2 at the 6 cusps over `d ∈ {4, 28}` and
  order 1 at the other 12; `deg poles = 6`.
* `Sections.lean`: `rᵢ = xᵢ/x₁` in `L(poles)`, the relations in the function field, `r₁ = 1`.
