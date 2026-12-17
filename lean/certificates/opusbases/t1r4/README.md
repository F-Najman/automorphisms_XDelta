# Table 1, row 4: X_Δ(26), Δ = {1, 3, 9, 17, 23, 25}, has exactly 8 automorphisms

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5 subagent).
Endpoint `Paper60.OpusBases.T1R4.table1_row4_full_aut` (module
`Paper60.OpusBases.T1R4.Classification`), in the form of `T1R6.table1_row6_full_aut`:
`let r := entries 4; Nat.card (Aut (gammaDelta r.level r.subgroup)) = 8 ∧ ∀ u, IsModular u`.

**Generators.** Run from `lean/` with `python3 -I -B` (Sage's Python). They reproduce the files
byte for byte (MD5 checked).

* `forms.py` writes `T1R4/Data.lean`, `RankData.lean` and `TensorData.lean`.
* `split.py` writes `T1R4/SplitData.lean`.

**Forms.** S₂(Γ_Δ(26)) = S₂(Γ₀(26)) ⊕ S₂(26, χ₁₃), with no weight-two cusp eta quotients and no
Brandt module at level 26.

* `T1R4/Char.lean`: φ is the quartic character mod 13 with φ(2) = i. It gives four weight-one
  series E j t = 26·E₁^{1,φʲ}(tτ) (j ∈ {1, 3}, t ∈ {1, 2}) with coefficients in ℤ[i], from Tau
  Ceti's `normalizedCharE1MFRaise`. Each series transforms under Γ_Δ(26) by the sign φ(d) = ±1.
* The four products with character φ·φ³ = 1, together with E₂(τ) − 2E₂(2τ), give the echelon
  basis x₀, x₁ of S₂(Γ₀(26)). The corrected series is Tau Ceti's `correctedE2`, vendored in
  `T1R4/Vendor/` because Tau Ceti's `WeightTwo/Basic` is not built in the shared checkout.
* The six products with character φ² = χ₁₃ give the basis x₂, x₃ of S₂(26, χ₁₃).
* **Cuspidality:** each x_i² is an integral combination of five weight-four cusp eta quotients on
  Γ₀(26) (Sturm length 29). So every slash of x_i tends to 0 (`Forms.zero_x`).

**Model.** The canonical model is `x₀² + x₁² = x₂² + x₃²` together with the cubic `C` of
`explore-shift8/table1-genus4/final45.sage`. Both identities are checked to the Sturm lengths 29
and 43 (index 84).

**Canonical coordinates.** These come from `W2`:

* rᵢ = `W2.rho` x₃ xᵢ;
* the divisor is `W2.canDiv`, of degree 6 by `Ramified26.genus_H`.

**Split model.** The split is over ℚ:

* Y = (x₀ − x₂, x₃ − x₁, x₃ + x₁, x₀ + x₂), followed by the change u = 21/(t − 1).
* disc_w F'(u, ·) = −588·A·B², with A = u(u + 21)(u² + 7u − 147) the simple branch points and
  B = u⁴ + 36u³ + 504u² + 3969u + 27783 the total ramification points.
* The branch polynomial is G = A·B, of degree 8. It has 8 distinct roots modulo 43, permuted by
  exactly 4 Möbius maps.
* So `X38.Bidegree.card_le` gives #Aut ≤ 2·4 = 8, which equals
  `Paper60.table1_modularAutomorphisms 4`.
