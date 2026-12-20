import Check84Spectrum
import Check84Stab
import Check84Tate
import CheckFourierClassification
import Paper60.X84Hecke.Result
import Paper60.OpusFour.TgapTable
import Paper60.X0Batch.Basic

/-! # Reduction of the automorphism bound for X₀(84) to a point count at 107

The full geometric group in characteristic 107 acts faithfully on the
rational Tate module transported by reduction. The spectral test implies
that every element commutes with the coefficient Frobenius. For the
specialized characteristic-zero subgroup we also have tameness.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.X84

open ModularCurve AlgebraicCurve IsLocalRing Paper60.Specialization OggPort
open scoped TensorProduct
noncomputable section
local instance : Fact (Nat.Prime 107) := ⟨by decide⟩
local notation "Qb" => AlgebraicClosure ℚ
local notation "Δ" => (⊤ : Subgroup (ZMod 84)ˣ)
local notation "Γ" => CohCarrier.GammaH 84 Δ
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 84 Δ)
local notation "Fa" => xHFunctionFieldBar 84 Δ
local notation "Ga" => (Fa ≃ₐ[Qb] Fa)
private theorem good : ¬ 107 ∣ 84 := by decide
private theorem hp : 2 ≠ (107 : ℕ) := by decide
theorem genus_ge : 2 ≤ Analytic.genus (gammaDelta 84 Δ) := by rw [X0Batch.genus84]; decide
private theorem large : 2 * Analytic.genus (gammaDelta 84 Δ) ≤ 107 := by rw [X0Batch.genus84]; decide

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 107)
  [CharP (ResidueField A) 107] [IsAlgClosed (ResidueField A)]
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 107)
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "G" => (X ≃ₐ[k] X)
local notation "Fr" => qExpArithFrobC 107 k Γ
local notation "ρ" => specializationRep 84 Δ good A hA 2 hp
local notation "F" => TateRealization.frob 84 Δ 2 σ

include hA hσ in
theorem fixed107 (g : G) : specialConj Fr g = g := by
  let : Finite G := finite_special_aut 84 Δ good genus_ge large k
  let : FiniteDimensional ℚ_[2] V := finiteV
  have hf : Function.Injective ρ := by
    apply specializationRep_injective
    exact special_tate_faithful_of_large 84 Δ good genus_ge k 2
      (mt (CharP.cast_eq_zero_iff k 107 2).mp (by decide)) large
  let K := AlgebraicClosure ℚ_[2]
  let b := Module.End.baseChangeHom ℚ_[2] K V
  have hi : Function.Injective b := LinearMap.baseChangeHom_injective ℚ_[2] V K
  have hq := congrArg b (frob_quad A hA σ hσ)
  have hc := congrArg b (quartic X84Hecke.ann_T)
  simp only [map_add, map_sub, map_pow, map_mul, map_zero, map_ofNat] at hq hc
  have hFH : Commute F H := TateRealization.frob_commutes 84 Δ 2 σ _
  refine fixed_of_hecke107 (b F) (b H) (b.toMonoidHom.comp ρ) (specialConj Fr)
    (hFH.map b) hq hc (hi.comp hf) ?_ g
  intro u
  exact (map_mul b _ _).symm.trans ((congrArg b
    (specializationRep_frobenius 84 Δ good A hA 2 hp σ hσ u)).trans (map_mul b _ _))

include hA hσ in
theorem order_of_count (hn : Nat.card {v : Place k X // Fr • v = v} = 12) :
    Nat.card (Analytic.Aut (gammaDelta 84 Δ)) = 24 := by
  let : Finite Ga := finite_fourierAut 84 Δ genus_ge
  let : IsCurveOver k X := by
    obtain ⟨⟨x, ht, hfin⟩, _⟩ :=
      exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd 84 Δ good A hA
    let : FiniteDimensional (IntermediateField.adjoin k ({(x : X)} : Set X)) X := hfin
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have he := card_fourierAut_eq_analytic 84 Δ genus_ge
  have hm := OpusFour.TgapTable.X0_84
  have ht : (Nat.card Ga : k) ≠ 0 := by
    rw [he, Ne, CharP.cast_eq_zero_iff k 107]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have hd : Nat.card Ga ∣ 12 * 106 := by
    refine card_dvd_fixed_mul Ga _ (specialization_injective 84 Δ good A hA genus_ge)
      Fr (fun a => baseAut_qExpArithFrobC_apply 107 k Γ a) ?_ hn ht
    intro g x
    have hc := specialConj_mul Fr (specialization 84 Δ good A hA
      (by rw [genusFF_eq_analyticGenus, X0Batch.genus84]; decide) g)
    rw [fixed107 A hA σ hσ] at hc
    exact congrArg (fun u => SemilinearAut.toRingAut u x) hc.symm
  rw [he] at hd
  generalize Nat.card (Analytic.Aut (gammaDelta 84 Δ)) = n at hd hm ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> first | rfl | exact absurd hd (by decide)

end
end Paper60.X84

#print axioms Paper60.X84.fixed107
#print axioms Paper60.X84.order_of_count
