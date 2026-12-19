# Table 1, row 3: X_Δ(25), Δ = {1, 7, 18, 24}, has exactly 10 automorphisms

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent).
Endpoint `Paper60.OpusBases.T1R3.table1_row3_full_aut` (module
`Paper60.OpusBases.T1R3.Classification`), in the form of `T1R5.table1_row5_full_aut`:
`let r := entries 3; Nat.card (Aut (gammaDelta r.level r.subgroup)) = 10 ∧ ∀ u, IsModular u`.
`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.

**Generators.** Run from `lean/` with `python3 -I -B` (Sage's Python), `forms.py` first (`split.py`
checks the quadric and the cubic against the generated `Data.lean`). They reproduce the files byte
for byte (MD5 checked).

* `forms.py` writes `T1R3/Data.lean`, `RankData.lean` and `TensorData.lean`.
* `split.py` writes `T1R3/SplitData.lean` and `BranchData.lean`.

**Forms.** S₂(Γ_Δ(25)) = ⊕ S₂(25, χ) over the four characters χ of order 5 mod 25 (each of
dimension one; S₂(Γ₀(25)) = 0).

* `T1R3/Char.lean`: ψ is the character mod 25 of order 20 with ψ(2) = ζ = e^{2πi/20}, ε the
  character mod 5 with ε(2) = i. ℤ[ζ] is encoded as ℤ[ζ₅][i] (pairs of quadruples). The series
  `E j = 50·E₁^{1,ψʲ}` (j ∈ {1, 3, 7, 9}) and `A a = E₁^{εᵃ,ε²}` (a ∈ {1, 3}) come from Tau Ceti's
  `normalizedCharE1MF`; ψʲ is primitive because ψʲ(6) ≠ 1 (`isPrimitive_of_six`).
* The four products P_k = E_j·A_a with (j, a) = (1, 1), (3, 3), (7, 3), (9, 1) have the characters
  ψ¹⁶, ψ⁸, ψ¹², ψ⁴, trivial on Δ (`prod_check`); each is a nonzero multiple of the newform of its
  character.
* The coordinates x₀, …, x₃ are Sage's echelon basis of S₂(Γ_H(25)), H = ⟨7⟩:
  `250 x_i = Σₖ cnum_ik P_k`, with integral coefficient tables (`chk_x`).

**Cuspidality** (`Forms.ct_P_zero`, the argument of `Row40Hecke.MinusForms`). By Tau Ceti's
`constantTermAt_charE1MF`, at a cusp with lower-left entry c the constant term of E₁^{1,ψʲ} vanishes
when 5 ∣ c, 25 ∤ c (then ψʲ(c) = 0), and that of E₁^{εᵃ,ε²} vanishes when 5 ∤ c (no term) or
25 ∣ c (then εᵃ(−c/5) = ε²(c/5) = 0). Constant terms are multiplicative, so every P_k is a cusp
form, and so are the x_i.

**Model.** The canonical model is Q = C = 0 with

* Q = x₁² − x₀x₂ − x₁x₃ + 2x₂x₃ − x₃²,
* C = x₀x₁x₂ − x₁²x₂ − x₀²x₃ + x₀x₂x₃ + x₁x₂x₃ − x₂²x₃ + x₀x₃² − x₁x₃².

The checks run to the Sturm lengths 51 and 76 (index 150). The pivot minor of the cubic reduction
and the three independence certificates are unimodular.

**Split model.** In terms of the newforms f_m of χᵐ, Q = f₁f₄ − f₂f₃, and the rulings are
f₂/f₁ = f₄/f₃ and f₃/f₁ = f₄/f₂; complex conjugation fixes each ruling and √5 ↦ −√5 exchanges
them. With g = (1 + √5)/2 the split coordinates over ℤ[g] are

* Y₀ = x₀ − g x₁ + (g − 1)x₂ − g x₃,
* Y₁ = λ_u((2 − g)x₀ + (g − 2)x₁ − x₃), Y₂ = λ_w((g + 1)x₀ − g x₁ − (g + 1)x₃),
* Y₃ = −19(x₀ − 2x₃), with λ_u = 1 − 4g, λ_w = 4g − 3 (norm −19),

so Y₀Y₃ − Y₁Y₂ = 19(g − 1)Q. The scalings make both branch polynomials monic over ℤ[g]:
disc_w F(u, ·) = κ_u G_u(u) and disc_u F(·, w) = κ_w G_w(w), G = G0 + g G1 of degree 12
(`Split.disc_id`, `discW_id`).

**No-swap argument** (`T1R3/NoSwap.lean`, a variant of `X38.Bidegree.card_le`, X38 unchanged).
If σ exchanged the rulings, then so would σ⁻¹ (a ruling-preserving σ⁻¹ would make u a Möbius
function of w), so σ(w) = M(u). Applying σ to F(u, w) = 0 and using `Complete33` gives
Fᵀ(M(T), m(W)) ∼ F(T, W) (`transform_exch`), and the covariance of discriminants with two matrices
(`root_of_transform₂`) shows that M maps the branch points of the first ruling into those of the
second. If no Möbius map does that, every automorphism preserves the rulings and
#Aut ≤ #(Möbius permutations of the first branch set) (`card_le_noswap`).

**Reduction modulo p = 21851** (`T1R3/LiftG.lean`, `BranchData.lean`). X² − X − 1 has the roots
r₁ = 10036, r₂ = 11816 mod p. For both reductions g ↦ rᵢ, G_u and G_w have twelve distinct roots
mod p. The image of g modulo a prime of the algebraic integers above p is r₁ or r₂
(`exists_lift_two`), and the complex roots of G_u, G_w lift their roots mod p for the same rᵢ.
For both i:

* `stabU1`, `stabU2`: the stabilizer count of `OpusFour.Mobius` (ordered triples of roots of G_u
  with matching cross ratios) is 10, so at most 10 Möbius maps permute the complex branch points
  of the first ruling (`ncard_images_le_reduction`);
* `isoUW1`, `isoUW2`: no ordered triple of roots of G_w has the cross ratios of the first three
  roots of G_u, so no complex Möbius map carries the first branch set into the second
  (`iso_reduction`).

Hence #Aut ≤ 10 = `Paper60.table1_modularAutomorphisms 3`, and all automorphisms are modular.
p = 21851 is the smallest prime for which all four reductions split.
