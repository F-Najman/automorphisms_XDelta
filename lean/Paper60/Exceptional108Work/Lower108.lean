import Paper60.Exceptional108Work.At108
import Paper60.Level63FiniteAutomorphisms
import Paper60.Level63ModularIndex

/-! # `X₀(108)`: finiteness, the genus of the function field, and the lower bound `216`

The automorphism group of the actual compact curve is finite (genus `10 ≥ 2`). The modular
automorphisms form a subgroup of order `108`, and Harrison's involution is not modular, so by
Lagrange the order is a multiple of `108` exceeding `108`, hence at least `216`. -/

namespace Paper60.Exceptional108

open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

abbrev Aut108 := Analytic.Aut (gammaDelta 108 ⊤)

local instance : FiniteCWType X108 :=
  (gammaDelta 108 ⊤).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k108_genus : TauCeti.genus ℂ K108 = 10 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X108)).trans gammaDelta108_genus)

instance finite_fieldAut : Finite (K108 ≃ₐ[ℂ] K108) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k108_genus]; decide)

/-- The automorphism group of the actual compact curve `X₀(108)` is finite. -/
instance finiteAut108 : Finite Aut108 :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X108) (Y := X108)).injective

theorem card_aut108_eq_card_fieldAut :
    Nat.card Aut108 = Nat.card (K108 ≃ₐ[ℂ] K108) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X108) (Y := X108))

theorem hundred_eight_dvd_card : 108 ∣ Nat.card Aut108 := by
  have h := (Analytic.modularAutSubgroup (gammaDelta 108 ⊤)).card_subgroup_dvd_card
  change Nat.card {u : Aut108 // Analytic.IsModular u} ∣ Nat.card Aut108 at h
  rwa [gamma0_108_modularAut_count] at h

/-- **Lower bound**: `X₀(108)` has at least `216` automorphisms. -/
theorem two_hundred_sixteen_le_card : 216 ≤ Nat.card Aut108 := by
  classical
  obtain ⟨u, hu⟩ := exists_nonmodular_gamma0_108
  have hsum := Nat.card_congr (Equiv.sumCompl (fun v : Aut108 ↦ Analytic.IsModular v))
  rw [Nat.card_sum, gamma0_108_modularAut_count] at hsum
  have hpos : 0 < Nat.card {v : Aut108 // ¬ Analytic.IsModular v} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨u, hu⟩⟩, inferInstance⟩
  obtain ⟨m, hm⟩ := hundred_eight_dvd_card
  omega

#print axioms two_hundred_sixteen_le_card

end
end Paper60.Exceptional108
