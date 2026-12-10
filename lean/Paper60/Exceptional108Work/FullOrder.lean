import Paper60.Exceptional108Work.Stab108
import Paper60.Exceptional108Work.Numeric108
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.Algebra.Order.Field.OrbifoldDeficit
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-! # `X₀(108)` has exactly `216` automorphisms

**Lower bound** (`Lower108`): the `108` modular automorphisms form a subgroup, and Harrison's
involution is not modular, so `216 ≤ |Aut X₀(108)|` by Lagrange.

**Upper bound** (a stabilizer argument with the Riemann–Hurwitz formula, independent of
Kenku–Momose and of any reduction modulo `p`).  Let `A = Aut(ℂ(X₀(108))/ℂ)`, finite of order
`n = |Aut X₀(108)|`, and let `E = ℂ(X₀(108))^A`.  Then `ℂ(X₀(108))/E` is Galois with group `A`,
and the tame Hurwitz formula reads `n (2γ - 2 + ∑_P (1 - 1/e_P)) = 18` (genus `10`), so also
`n ≤ 756`.  The translation `τ ↦ τ + 1/6` normalizes `Γ₀(108)`, fixes the cusp `∞` and has exact
order `6` on the curve (`Stab108`); so the stabilizer of the place `∞` in `A`, whose order is the
ramification index `e_∞` (orbit–stabilizer and the fundamental identity, all residue degrees
being one over `ℂ`), has order divisible by `6`.  The finite arithmetic of `Numeric108` then
leaves only `n = 216`. -/

namespace Paper60.Exceptional108

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

noncomputable section

abbrev A108 := K108 ≃ₐ[ℂ] K108

abbrev E108 : IntermediateField ℂ K108 := IntermediateField.fixedField (⊤ : Subgroup A108)

/-! ### Field automorphisms as elements of the Galois group over the fixed field -/

/-- An automorphism of `K108` over `ℂ` is an automorphism over the fixed field of all of them. -/
def toGal : A108 →* (K108 ≃ₐ[E108] K108) where
  toFun φ :=
    { φ with
      commutes' := fun r ↦
        (IntermediateField.mem_fixedField_iff _ _).mp r.2 φ (Subgroup.mem_top φ) }
  map_one' := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl

theorem toGal_injective : Function.Injective toGal := fun _ _ h ↦
  AlgEquiv.ext fun x ↦ congrArg (fun f : K108 ≃ₐ[E108] K108 ↦ f x) h

theorem toGal_smul (φ : A108) (P : Place ℂ K108) : toGal φ • P = P.map φ := by
  rw [Place.smul_eq_map]
  rfl

/-! ### Pulling back along the order-six modular automorphism -/

theorem comap_mul' (u v : Aut108) :
    comapAlgEquiv (u * v) = comapAlgEquiv v * comapAlgEquiv u := by
  ext f x
  rfl

theorem comap_one' : comapAlgEquiv (1 : Aut108) = 1 := by
  ext f x
  rfl

theorem comap_pow' (u : Aut108) (k : ℕ) : comapAlgEquiv (u ^ k) = comapAlgEquiv u ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, comap_one']
  | succ k ih => rw [pow_succ, comap_mul', ih, pow_succ']

theorem points_comap (u : Aut108) (x : X108) :
    MeromorphicComparison.points (comapAlgEquiv u) x = u x :=
  congrArg (fun v : Aut108 ↦ v x)
    ((MeromorphicComparison.comapEquiv (X := X108) (Y := X108)).left_inv u)

/-- The Galois element coming from `τ ↦ τ + 1/6`. -/
abbrev psi : K108 ≃ₐ[E108] K108 := toGal (comapAlgEquiv tAut)

theorem psi_pow_eq_one_iff (k : ℕ) : psi ^ k = 1 ↔ tAut ^ k = 1 := by
  rw [← map_pow, ← comap_pow', ← map_one toGal, toGal_injective.eq_iff, ← comap_one']
  exact (MeromorphicComparison.comapEquiv (X := X108) (Y := X108)).injective.eq_iff

theorem orderOf_psi : orderOf psi = 6 := by
  have h6 : psi ^ 6 = 1 := (psi_pow_eq_one_iff 6).mpr tAut_pow_six
  have h2 : psi ^ 2 ≠ 1 := fun h ↦ tAut_pow_two_ne ((psi_pow_eq_one_iff 2).mp h)
  have h3 : psi ^ 3 ≠ 1 := fun h ↦ tAut_pow_three_ne ((psi_pow_eq_one_iff 3).mp h)
  have hd : orderOf psi ∈ Nat.divisors 6 :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one h6, by norm_num⟩
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with h | h | h | h
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, h]; exact one_dvd _) h2
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, h]) h2
  · exact absurd (by rw [← orderOf_dvd_iff_pow_eq_one, h]) h3
  · exact h

theorem psi_inv_smul_infinityPlace : psi⁻¹ • infinityPlace = infinityPlace := by
  rw [← map_inv, toGal_smul]
  have h := MeromorphicComparison.place_points (comapAlgEquiv tAut) infinityPoint
  rw [points_comap, tAut_infinityPoint] at h
  exact h.symm

theorem psi_mem_stabilizer :
    psi ∈ MulAction.stabilizer (K108 ≃ₐ[E108] K108) infinityPlace := by
  have h : psi⁻¹ ∈ MulAction.stabilizer (K108 ≃ₐ[E108] K108) infinityPlace :=
    psi_inv_smul_infinityPlace
  simpa using inv_mem h

theorem six_dvd_card_stabilizer :
    6 ∣ Nat.card (MulAction.stabilizer (K108 ≃ₐ[E108] K108) infinityPlace) := by
  have h := orderOf_dvd_natCard (⟨psi, psi_mem_stabilizer⟩ :
    MulAction.stabilizer (K108 ≃ₐ[E108] K108) infinityPlace)
  rwa [Subgroup.orderOf_mk, orderOf_psi] at h

/-! ### The ramification index at `∞` -/

theorem k108_isFunctionField : IsFunctionField ℂ K108 := MeromorphicFunction.isFunctionField

theorem e108_isFunctionField : IsFunctionField ℂ E108 :=
  k108_isFunctionField.fixedField (⊤ : Subgroup A108)

/-- The ramification index of `∞` over the quotient by the full automorphism group is the order
of the stabilizer of the place `∞` (all residue degrees are one over `ℂ`). -/
theorem ramificationIdx_infinity_eq_card_stabilizer :
    (infinityPlace.restrict ℂ E108).ramificationIdxIn K108 =
      Nat.card (MulAction.stabilizer (K108 ≃ₐ[E108] K108) infinityPlace) := by
  rw [Place.ramificationIdxIn_eq_ramificationIdx (P' := infinityPlace) rfl]
  have h1 := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := ℂ) (F := E108)
    infinityPlace
  have h2 := Place.ncard_mul_card_stabilizer_eq_finrank (k := ℂ) (F := E108) infinityPlace
  have hf : Place.relativeDegree ℂ E108 infinityPlace = 1 := by
    have h := Place.degree_eq_degree_restrict_mul_relativeDegree ℂ E108 infinityPlace
    rw [Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := infinityPlace)
      k108_isFunctionField, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField
      (P := infinityPlace.restrict ℂ E108) e108_isFunctionField, one_mul] at h
    exact h.symm
  rw [hf, mul_one] at h1
  have hpos : 0 < Module.finrank E108 K108 := Module.finrank_pos
  have hr : 0 < {Q : Place ℂ K108 | Q.restrict ℂ E108 = infinityPlace.restrict ℂ E108}.ncard := by
    rcases Nat.eq_zero_or_pos
      {Q : Place ℂ K108 | Q.restrict ℂ E108 = infinityPlace.restrict ℂ E108}.ncard with h | h
    · rw [h, zero_mul] at h1
      omega
    · exact h
  exact Nat.eq_of_mul_eq_mul_left hr (h1.trans h2.symm)

theorem six_dvd_ramificationIdx_infinity :
    6 ∣ (infinityPlace.restrict ℂ E108).ramificationIdxIn K108 := by
  rw [ramificationIdx_infinity_eq_card_stabilizer]
  exact six_dvd_card_stabilizer

theorem one_lt_ramificationIdx_infinity :
    1 < (infinityPlace.restrict ℂ E108).ramificationIdxIn K108 := by
  have hpos : 0 < (infinityPlace.restrict ℂ E108).ramificationIdxIn K108 := by
    rw [Place.ramificationIdxIn_eq_ramificationIdx (P' := infinityPlace) rfl]
    exact Place.ramificationIdx_pos (F := E108) infinityPlace
  obtain ⟨m, hm⟩ := six_dvd_ramificationIdx_infinity
  omega

/-! ### The Riemann–Hurwitz formula for the full automorphism group -/

/-- **Riemann–Hurwitz** for `ℂ(X₀(108))` over the fixed field of all its automorphisms. -/
theorem hurwitz108 : ∃ (γ : ℕ) (s : Finset (Place ℂ E108)),
    (∀ P, P ∈ s ↔ 1 < P.ramificationIdxIn K108) ∧
    (Nat.card A108 : ℚ) *
      (2 * γ - 2 + ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn K108 : ℚ))) = 18 := by
  classical
  have hF := k108_isFunctionField
  have hex : IsIntegrallyClosedIn ℂ K108 := isIntegrallyClosedIn_of_isAlgClosed
  let G : Subgroup A108 := ⊤
  have hcard : Module.finrank E108 K108 = Nat.card G :=
    (IsGaloisGroup.card_eq_finrank G E108 K108).symm
  have hFE : IsFunctionField ℂ E108 := e108_isFunctionField
  have hexE : IsIntegrallyClosedIn ℂ E108 := E108.val.isIntegrallyClosedIn E108.val.injective hex
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hF hFE
  let s : Finset (Place ℂ E108) := hfinite.toFinset
  have hhur : 2 * (genus ℂ K108 : ℤ) - 2 =
      Module.finrank E108 K108 * (2 * (genus ℂ E108 : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent ℂ K108 hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr
      (fun P ↦ Place.isTame_of_charZero ℂ E108 P)
    rwa [geometricDegree_eq_finrank] at this
  have hbranch : (Divisor.degree (Divisor.tameDifferent ℂ K108 hFE) : ℚ) =
      Module.finrank E108 K108 *
        ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn K108 : ℚ)) * P.degree := by
    refine Divisor.degree_tameDifferent_eq_finrank_mul_sum hFE hF s fun P' hP' ↦ ?_
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  have hdeg (P : Place ℂ E108) : P.degree = 1 :=
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := P) hFE
  have hG : Nat.card G = Nat.card A108 := Subgroup.card_top
  refine ⟨genus ℂ E108, s, fun P ↦ hfinite.mem_toFinset, ?_⟩
  have hq := congrArg (fun n : ℤ ↦ (n : ℚ)) hhur
  push_cast at hq
  rw [hbranch, k108_genus, hcard, hG] at hq
  simp only [hdeg, Nat.cast_one, mul_one] at hq
  push_cast at hq
  linear_combination -hq

/-! ### The order -/

theorem card_fieldAut_le_756 : Nat.card A108 ≤ 756 := by
  have h := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero (F := K108)
    k108_isFunctionField isIntegrallyClosedIn_of_isAlgClosed (by rw [k108_genus]; decide)
  rwa [k108_genus] at h

end
end Paper60.Exceptional108

namespace Paper60

open Exceptional108

/-- **`X₀(108)` has exactly `216` automorphisms**: the `108` modular ones and `108` others
(Harrison). -/
theorem card_gamma0_108_aut : Nat.card (Analytic.Aut (gammaDelta 108 ⊤)) = 216 := by
  classical
  obtain ⟨γ, s, hs, h⟩ := hurwitz108
  have hn := two_hundred_sixteen_le_card
  have hdvd := hundred_eight_dvd_card
  change Nat.card Aut108 = 216
  rw [card_aut108_eq_card_fieldAut] at hn hdvd ⊢
  exact branch_data_forces s (fun P ↦ P.ramificationIdxIn K108) (infinityPlace.restrict ℂ E108)
    ((hs _).mpr one_lt_ramificationIdx_infinity) six_dvd_ramificationIdx_infinity
    (fun P hP ↦ (hs P).mp hP) γ _ hn card_fieldAut_le_756 hdvd h

#print axioms card_gamma0_108_aut
#print axioms Exceptional108.two_hundred_sixteen_le_card
#print axioms Exceptional108.hurwitz108
#print axioms Exceptional108.six_dvd_ramificationIdx_infinity
#print axioms Exceptional108.tAut_infinityPoint
#print axioms Exceptional108.branch_data_forces

end Paper60
