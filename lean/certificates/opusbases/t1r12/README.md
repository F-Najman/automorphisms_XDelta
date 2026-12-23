# Table 1, row 12: X_Δ(36), Δ = ⟨−1, 17, 19⟩, has exactly 36 automorphisms

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent).

Endpoint `Paper60.OpusBases.T1R12.table1_row12_full_aut` (module
`Paper60.OpusBases.T1R12.Classification`), in the form of `T1R5.table1_row5_full_aut`:
`let r := entries 12; Nat.card (Aut (gammaDelta r.level r.subgroup)) = 36 ∧ ∀ u, IsModular u`.
Also `T1R12.field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 36`.

## Generators

Run from `lean/`:

* `python3 -I -B certificates/opusbases/t1r12/forms.py` (Sage's Python) writes `T1R12/Data.lean`,
  `RankData.lean` and `TorusData.lean`. A second run reproduces them byte for byte:

  ```
  abb25475c8f093c84d90174f93238d4a  Paper60/OpusBases/T1R12/Data.lean
  99c4484085fd14939fc8191e6c6f20f4  Paper60/OpusBases/T1R12/RankData.lean
  f4feaff550721834f24102af59899efc  Paper60/OpusBases/T1R12/TorusData.lean
  ```

* `sage certificates/opusbases/t1r12/explore.sage` records where the coordinates come from (it is
  not needed for the Lean data). It recomputes the canonical model as in `explore-t1/setup.sage`,
  the Lie algebra of the surface quadrics `Q_S` (whose echelon basis `EQ` is taken from the Magma
  computation `explore-t1/dp6.m`), the toric coordinates over ℚ(ω), and their expressions `CNUM` in
  the Eisenstein products.

## Forms (`Char`, `Forms`)

S₂(Γ_Δ(36)) = S₂(Γ₀(36)) ⊕ S₂(36, ψ) ⊕ S₂(36, ψ̄), dimensions 1 + 3 + 3, ψ the cubic character
mod 9 with ψ(2) = ω.

* **Characters.** All take values in the sixth roots of unity ζᵉ, ζ = 1 + ω. `mkChar m e` is the
  character mod m with exponent function e; its values are tables in ℤ[ω] (pairs (a, b) ↦ a + bω,
  `L21.toC`). The characters are χ₋₃, χ₋₄, χ₁₂, ψ, ψ̄, κ = χ₋₄ψ and κ̄ = χ₋₄ψ̄. Primitivity uses
  `Row40Hecke.Minus.isPrimitive_of_forall_not_factorsThrough` with the units 13 ≡ 1 (12) and
  19 ≡ 1 (18) at level 36.
* **Series.** Tau Ceti's `normalizedCharE1MF` at the natural level u v = 36:
  A₁ = 72·E₁^{1,κ}, A₂ = 72·E₁^{1,κ̄}, B = E₁^{χ₋₃,χ₁₂}, C₁ = E₁^{χ₋₄,ψ}, C₂ = E₁^{χ₋₄,ψ̄}.
  Their coefficients are divisor sums (`coeff_S`); the constant term of A₁, A₂ is −Σ_{a<36} aκ(a).
* **Products.** P₀ = A₁C₂ (trivial character), P₁ = A₁B, P₂ = A₂C₂, P₃ = BC₁ (ψ), P₄ = A₂B,
  P₅ = A₁C₁, P₆ = BC₂ (ψ̄).
  * They are **cusp forms**. By `constantTermAt_charE1MF`, at a cusp a/c the constant term
    vanishes for A₁, A₂ when c is not prime to 36 and 36 ∤ c, for B when (12 ∤ c or 36 ∣ c) and
    (3 ∤ c or 6 ∣ c or 9 ∣ c), and for C₁, C₂ when (9 ∤ c or 18 ∣ c) and (4 ∤ c or 12 ∣ c). For
    each product one of the two conditions holds at every c (`omega`). Constant terms are
    multiplicative.
  * They are **Γ_Δ(36)-invariant**: the product of the four character values is 1 at
    d ∈ {1, 17, 19, 35} (`prod_check`).
* **Coordinates.** zᵢ = Σₖ (cnum_ik/72) Pₖ (`CNUM` in `forms.py`):
  * z₀ = (1+ω)/72·P₀ (equal to η(6τ)⁴ = q − 4q⁷ + …; checked in Sage only, not used);
  * z₁ = −ω/72·P₄ − ωP₆, z₃ = −ω/72·P₄ + (1+ω)P₆, z₅ = (1+ω)/72·P₅ (character ψ̄);
  * z₂ = −ω/72·P₂, z₄ = (1+ω)/72·P₁ + (1+ω)P₃, z₆ = (1+ω)/72·P₁ − ωP₃ (character ψ).

  Their coefficients lie in ℤ[ω] and each starts with q. They are the toric coordinates, with
  weights (0,0), (1,0), (1,1), (0,1), (−1,0), (−1,−1), (0,−1). The exploration's UNVERIFIED
  point is settled: each toric coordinate is character-pure (`explore.sage`; Lean does not use
  this).
* **Model.** Below the weight-four Sturm length 73 (index 216), the coefficient tables satisfy:
  * the nine binomials of `DP6`, all with coefficient one;
  * the curve quadric C = z₁z₂ + ωz₂z₃ + ωz₃z₄ + z₄z₅ + ω²z₅z₆ + ω²z₆z₁.

  C cannot be made rational in toric coordinates with these binomials: the invariant
  c₁₂c₃₄c₅₆/(c₂₃c₄₅c₆₁) of the torus is ω² (a hexagon symmetry can only invert it). In Lean,
  C = CA + ω·CB with CA, CB integral.
* **Independence.** The 7 forms and the 18 products `pairs` (the monomials of `X100.pairs`, the
  pivots being those of X100) are independent: sample matrices over ℤ[ω] with inverses scaled by
  18 and 108 (`RankData`).

## The argument (`Sections`, `Curve`, `Bound`, `Classification`)

* **Canonical coordinates.** rᵢ = W2.rho z₀ zᵢ, in the Riemann–Roch space of `W2.canDiv z₀`
  (degree 12, from `T1Row12.genus_H`).
* **Step 1** (`Curve.step1`), as at X₀(100).
  * On the torus, `torus_cert` shows that 72t lies in the ideal of
    s²t²·(C, D₁·C, D₂·C)(tv(s, t)), with ℤ[ω] cofactors verified by `linear_combination` modulo
    ω² + ω + 1.
  * On the boundary, the binomials kill the products of non-adjacent coordinates, and
    x_a x_b · C kills the edge products. So a common zero is a vertex, and the edge entry of C is
    a unit (1, ω or ω²).
* **Classification.** The vertices give `hvert`, and `DP6.classify` makes the action monomial
  with one of the 12 hexagon symmetries (`classify12`).
* **Torus kernel** (`tc`, `kernel12`). The six edge coefficients force ν₁ν₂ = ν₂ν₃ = ⋯ = ν₆ν₁.
  The binomials z₁z₃ − z₀z₂ and z₂z₄ − z₀z₃ force ν₁² = ν₀ν₂ and ν₂² = ν₀ν₁. So
  ν = ν₀(1, a, a², a, a², a, a²) with a³ = 1. (The diamond operators act this way on the
  character-pure coordinates; this remark is not used.)
* **Count** (`Bound.card_le`). σ ↦ (hexagon symmetry, a) is injective into
  goodSet × nthRootsFinset 3 1, by `X100.faithful`. So #Aut ≤ 12 · 3 = 36, which equals
  `Paper60.table1_modularAutomorphisms 12`. Hence #Aut = 36 and all automorphisms are modular.

## Checks

* `lake build Paper60.OpusBases.T1R12.Classification`: 9 new modules, no warnings.
* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `table1_row12_full_aut`,
  `field_bound`, `card_le`, `kernel12`, `classify12` and the intermediate reports.
* `lake env leanchecker -v` on the 9 modules exits 0 (1 min 40 s, 30 GB peak, under
  `MemoryMax=120G`).
* There are no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `extern`
  in `Paper60/OpusBases/T1R12/`.
* Not done: `Paper60.lean`, `Audit.lean` and the shared lists are unchanged; that is for the
  integrator.
