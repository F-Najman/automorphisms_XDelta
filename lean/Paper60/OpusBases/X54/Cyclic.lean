import Paper60.OpusBases.X81.Cubic

/-! # A cyclic cubic extension of `ℂ(w)`

Let `F` be a field over `ℂ`, `w ∈ F` transcendental and `t ∈ F` with `t³ = R ∈ ℂ(w)`, where `R`
is not a cube in `ℂ(w)`.

* `X³ − R` is the minimal polynomial of `t` over `ℂ(w)`, so `1, t, t²` are independent over
  `ℂ(w)` (`coeffs_eq_zero`), and if `ℂ(w, t) = F` at most three automorphisms of `F` fix `ℂ(w)`
  (`card_fixing_le`).
* `g(w)` is not a cube in `ℂ(w)` when `g` has a simple root (`no_cube_of_simple_root`). -/

namespace Paper60.OpusBases.X54

open Polynomial
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

theorem rootMultiplicity_cube {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) :
    (p ^ 3).rootMultiplicity x = 3 * p.rootMultiplicity x := by
  rw [show p ^ 3 = p * (p * p) by ring, rootMultiplicity_mul (by simp [hp]),
    rootMultiplicity_mul (by simp [hp])]
  ring

/-- **`g(w)` is not a cube in `ℂ(w)` when `g` has a simple root.** -/
theorem no_cube_of_simple_root {w z : F} (hw : Transcendental ℂ w) (g h : ℂ[X]) (x₀ : ℂ)
    (hg : g = (X - C x₀) * h) (hh : h.eval x₀ ≠ 0) (hz : z ∈ ℂ⟮w⟯) : z ^ 3 ≠ aeval w g := by
  intro hy
  set e := RatFunc.algEquivOfTranscendental w hw
  obtain ⟨r, hr⟩ := e.surjective ⟨z, hz⟩
  have hzr : z = aeval w r.num / aeval w r.denom := by
    have := RatFunc.algEquivOfTranscendental_apply w hw r
    rw [hr] at this
    exact this
  have hD : aeval w r.denom ≠ 0 := by
    intro h0
    exact r.denom_ne_zero ((transcendental_iff.mp hw) _ h0)
  rw [hzr, div_pow, div_eq_iff (pow_ne_zero _ hD)] at hy
  have hpoly : r.num ^ 3 = r.denom ^ 3 * g := by
    have : aeval w (r.num ^ 3 - r.denom ^ 3 * g) = 0 := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination hy
    exact sub_eq_zero.mp ((transcendental_iff.mp hw) _ this)
  have hh0 : h ≠ 0 := fun e ↦ hh (by rw [e, eval_zero])
  have hg0 : g ≠ 0 := by rw [hg]; exact mul_ne_zero (X_sub_C_ne_zero x₀) hh0
  have hN : r.num ≠ 0 := by
    intro e
    rw [e, zero_pow (by norm_num)] at hpoly
    exact (mul_ne_zero (pow_ne_zero 3 r.denom_ne_zero) hg0) hpoly.symm
  have hm := congrArg (fun P : ℂ[X] ↦ P.rootMultiplicity x₀) hpoly
  rw [rootMultiplicity_cube hN, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3
    r.denom_ne_zero) hg0), rootMultiplicity_cube r.denom_ne_zero, hg,
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero x₀) hh0), rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero hh] at hm
  omega

variable {w t : F} (R : ℂ⟮w⟯) (hR : ∀ z : ℂ⟮w⟯, z ^ 3 ≠ R) (ht : t ^ 3 = R)
include hR ht

/-- The cubic `X³ − R` over `ℂ(w)`. -/
private def cubicPoly : ℂ⟮w⟯[X] := X ^ 3 - C R

omit hR ht in
private theorem cubicPoly_monic : (cubicPoly R).Monic := by
  unfold cubicPoly
  monicity!

omit hR ht in
private theorem cubicPoly_natDegree : (cubicPoly R).natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

omit ht in
private theorem cubicPoly_irreducible : Irreducible (cubicPoly R) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubicPoly_natDegree]; decide
  · intro ρ hρ
    simp only [cubicPoly, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hρ
    exact hR ρ hρ

private theorem minpoly_eq : minpoly ℂ⟮w⟯ t = cubicPoly R := by
  refine (minpoly.eq_of_irreducible_of_monic (cubicPoly_irreducible R hR) ?_
    (cubicPoly_monic R)).symm
  simp only [cubicPoly, map_sub, map_pow, aeval_X, aeval_C]
  rw [ht]
  simp

/-- **`1, t, t²` are independent over `ℂ(w)`.** -/
theorem coeffs_eq_zero (c₀ c₁ c₂ : ℂ⟮w⟯)
    (h : (c₀ : F) + c₁ * t + c₂ * t ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let q : ℂ⟮w⟯[X] := C c₂ * X ^ 2 + C c₁ * X + C c₀
  have hq : aeval t q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change ((c₂ : F) * t ^ 2 + c₁ * t + c₀) = 0
    linear_combination h
  have hq0 : q = 0 := by
    by_contra hne
    have hdvd := minpoly.dvd ℂ⟮w⟯ t hq
    rw [minpoly_eq R hR ht] at hdvd
    have hle := natDegree_le_of_dvd hdvd hne
    rw [cubicPoly_natDegree] at hle
    have : q.natDegree ≤ 2 := by
      simp only [q]
      compute_degree
    omega
  have hc (i : ℕ) := congrArg (fun r : ℂ⟮w⟯[X] ↦ r.coeff i) hq0
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  simp [q, coeff_X, coeff_X_pow, coeff_C] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-- The same, for elements of `F` known to lie in `ℂ(w)`. -/
theorem coeffs_eq_zero' {c₀ c₁ c₂ : F} (h₀ : c₀ ∈ ℂ⟮w⟯) (h₁ : c₁ ∈ ℂ⟮w⟯) (h₂ : c₂ ∈ ℂ⟮w⟯)
    (h : c₀ + c₁ * t + c₂ * t ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨e0, e1, e2⟩ := coeffs_eq_zero R hR ht ⟨c₀, h₀⟩ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ h
  exact ⟨congrArg Subtype.val e0, congrArg Subtype.val e1, congrArg Subtype.val e2⟩

/-- `t ∉ ℂ(w)`. -/
theorem not_mem : t ∉ ℂ⟮w⟯ := by
  intro hm
  have := (coeffs_eq_zero' R hR ht (neg_mem hm) (one_mem _) (zero_mem _) (by ring)).2.1
  exact one_ne_zero this

/-- **At most three automorphisms fix `ℂ(w)`** when `F = ℂ(w, t)`. -/
theorem card_fixing_le (hgen : ℂ⟮w, t⟯ = ⊤) : Nat.card ℂ⟮w⟯.fixingSubgroup ≤ 3 := by
  have hint : IsIntegral ℂ⟮w⟯ t := by
    refine ⟨cubicPoly R, cubicPoly_monic R, ?_⟩
    rw [← aeval_def]
    simp only [cubicPoly, map_sub, map_pow, aeval_X, aeval_C]
    rw [ht]
    simp
  have htop : ℂ⟮w⟯⟮t⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℂ
    rw [IntermediateField.restrictScalars_top, IntermediateField.adjoin_adjoin_left]
    rw [show ({w} : Set F) ∪ {t} = {w, t} by ext; simp [or_comm]]
    exact hgen
  have hfin : Module.finrank ℂ⟮w⟯ F = 3 := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint,
      minpoly_eq R hR ht, cubicPoly_natDegree]
  have : FiniteDimensional ℂ⟮w⟯ F := Module.finite_of_finrank_eq_succ hfin
  calc Nat.card ℂ⟮w⟯.fixingSubgroup = Nat.card (F ≃ₐ[ℂ⟮w⟯] F) :=
        Nat.card_congr (IntermediateField.fixingSubgroupEquiv ℂ⟮w⟯).toEquiv
    _ ≤ Nat.card (F →ₐ[ℂ⟮w⟯] F) := by
        apply Nat.card_le_card_of_injective (fun f : F ≃ₐ[ℂ⟮w⟯] F ↦ (f : F →ₐ[ℂ⟮w⟯] F))
        intro f g h
        exact AlgEquiv.coe_toAlgHom_injective h
    _ ≤ Module.finrank ℂ⟮w⟯ F := card_algHom_le_finrank ℂ⟮w⟯ F F
    _ = 3 := hfin

end

end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.no_cube_of_simple_root
#print axioms Paper60.OpusBases.X54.coeffs_eq_zero
#print axioms Paper60.OpusBases.X54.card_fixing_le
