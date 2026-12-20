import Check69Spectrum
import Check69Tate
import Check84Stab
import CheckFourierClassification
import Paper60.OpusFour.TgapBases

/-! # The 41 and 17 divisibility bounds for X₀(69)

Frobenius commutes with the full special automorphism group at each prime.
For the subgroup from characteristic zero, the order thus divides the
number of rational places times p − 1 whenever p does not divide the order.
The 41 bound supplies exactly this last condition for 17. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.X69

open ModularCurve AlgebraicCurve IsLocalRing Paper60.Specialization OggPort
open scoped TensorProduct
noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Δ" => (⊤ : Subgroup (ZMod 69)ˣ)
local notation "Γ" => CohCarrier.GammaH 69 Δ
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 69 Δ)
local notation "Fa" => xHFunctionFieldBar 69 Δ
local notation "Ga" => (Fa ≃ₐ[Qb] Fa)

section Count

variable {q n : ℕ} [Fact (Nat.Prime (q+1))]
  (A : ValuationSubring Qb) (hA : A.LiesOverPrime (q+1))
  [CharP (ResidueField A) (q+1)] [IsAlgClosed (ResidueField A)]
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "Fr" => qExpArithFrobC (q+1) k Γ

include hA in
private theorem order_of_count (good : ¬ (q+1) ∣ 69)
    (htame : ¬ (q+1) ∣ Nat.card (Analytic.Aut (gammaDelta 69 Δ)))
    (hfix : ∀ g : X ≃ₐ[k] X, specialConj Fr g = g)
    (hn : Nat.card {v : Place k X // Fr • v = v} = n) :
    Nat.card (Analytic.Aut (gammaDelta 69 Δ)) ∣ n * q := by
  have genus_ge := P17.genus_ge
  let : Finite Ga := finite_fourierAut 69 Δ genus_ge
  let : IsCurveOver k X := by
    obtain ⟨⟨x, ht, hfin⟩, _⟩ :=
      exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd 69 Δ good A hA
    let : FiniteDimensional (IntermediateField.adjoin k ({(x : X)} : Set X)) X := hfin
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have he := card_fourierAut_eq_analytic 69 Δ genus_ge
  have ht : (Nat.card Ga : k) ≠ 0 := by
    rw [he, Ne, CharP.cast_eq_zero_iff k (q+1)]
    exact htame
  rw [← he]
  refine card_dvd_fixed_mul Ga _ (specialization_injective 69 Δ good A hA genus_ge)
    Fr (fun a => baseAut_qExpArithFrobC_apply (q+1) k Γ a) ?_ hn ht
  intro g x
  have hc := specialConj_mul Fr (specialization 69 Δ good A hA
    (by rw [genusFF_eq_analyticGenus, X0Batch.Cover69.base_genus]; decide) g)
  rw [hfix] at hc
  exact congrArg (fun u => SemilinearAut.toRingAut u x) hc.symm

end Count

namespace P17

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private theorem good : ¬ 17 ∣ 69 := by decide
private theorem hne : 2 ≠ (17 : ℕ) := by decide
private theorem large : 2 * Analytic.genus (gammaDelta 69 Δ) ≤ 17 := by rw [X0Batch.Cover69.base_genus]; decide

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 17)
  [CharP (ResidueField A) 17] [IsAlgClosed (ResidueField A)]
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 17)
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "G" => (X ≃ₐ[k] X)
local notation "Fr" => qExpArithFrobC 17 k Γ
local notation "ρ" => specializationRep 69 Δ good A hA 2 hne
local notation "F" => TateRealization.frob 69 Δ 2 σ

include hA hσ in
theorem fixed17 (g : G) : specialConj Fr g = g := by
  let : Finite G := finite_special_aut 69 Δ good genus_ge large k
  let : FiniteDimensional ℚ_[2] V := finiteV
  have hf : Function.Injective ρ := by
    apply specializationRep_injective
    exact special_tate_faithful_of_large 69 Δ good genus_ge k 2
      (mt (CharP.cast_eq_zero_iff k 17 2).mp (by decide)) large
  let K := AlgebraicClosure ℚ_[2]
  let b := Module.End.baseChangeHom ℚ_[2] K V
  have hi : Function.Injective b := LinearMap.baseChangeHom_injective ℚ_[2] V K
  have hq := congrArg b (frob_quad A hA σ hσ)
  have hc := congrArg b (quintic X69Hecke.ann_T17)
  simp only [map_add, map_sub, map_pow, map_mul, map_zero, map_ofNat] at hq hc
  have hFH : Commute F H := TateRealization.frob_commutes 69 Δ 2 σ _
  refine fixed_of_hecke17 (b F) (b H) (b.toMonoidHom.comp ρ) (specialConj Fr)
    (hFH.map b) hq hc (hi.comp hf) ?_ g
  intro u
  exact (map_mul b _ _).symm.trans ((congrArg b
    (specializationRep_frobenius 69 Δ good A hA 2 hne σ hσ u)).trans (map_mul b _ _))

theorem order_dvd (htame : ¬ 17 ∣ Nat.card (Analytic.Aut (gammaDelta 69 Δ))) :
    Nat.card (Analytic.Aut (gammaDelta 69 Δ)) ∣ 12 * 16 := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨17, by decide⟩
  change A.LiesOverPrime 17 at hA
  have : CharP (ResidueField A) 17 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  let : Fact (Nat.Prime (16 + 1)) := ⟨by decide⟩
  let : CharP (ResidueField A) (16 + 1) := inferInstanceAs (CharP (ResidueField A) 17)
  exact order_of_count (q := 16) A hA good htame (fixed17 A hA σ hσ) (rational_places A hA σ hσ)

end P17

namespace P41

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩
private theorem good : ¬ 41 ∣ 69 := by decide
private theorem hne : 2 ≠ (41 : ℕ) := by decide
private theorem large : 2 * Analytic.genus (gammaDelta 69 Δ) ≤ 41 := by rw [X0Batch.Cover69.base_genus]; decide

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 41)
  [CharP (ResidueField A) 41] [IsAlgClosed (ResidueField A)]
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 41)
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "G" => (X ≃ₐ[k] X)
local notation "Fr" => qExpArithFrobC 41 k Γ
local notation "ρ" => specializationRep 69 Δ good A hA 2 hne
local notation "F" => TateRealization.frob 69 Δ 2 σ

include hA hσ in
theorem fixed41 (g : G) : specialConj Fr g = g := by
  let : Finite G := finite_special_aut 69 Δ good genus_ge large k
  let : FiniteDimensional ℚ_[2] V := finiteV
  have hf : Function.Injective ρ := by
    apply specializationRep_injective
    exact special_tate_faithful_of_large 69 Δ good genus_ge k 2
      (mt (CharP.cast_eq_zero_iff k 41 2).mp (by decide)) large
  let K := AlgebraicClosure ℚ_[2]
  let b := Module.End.baseChangeHom ℚ_[2] K V
  have hi : Function.Injective b := LinearMap.baseChangeHom_injective ℚ_[2] V K
  have hq := congrArg b (frob_quad A hA σ hσ)
  have hc := congrArg b (quintic X69Hecke.ann_T41)
  simp only [map_add, map_sub, map_pow, map_mul, map_zero, map_ofNat] at hq hc
  have hFH : Commute F H := TateRealization.frob_commutes 69 Δ 2 σ _
  refine fixed_of_hecke41 (b F) (b H) (b.toMonoidHom.comp ρ) (specialConj Fr)
    (hFH.map b) hq hc (hi.comp hf) ?_ g
  intro u
  exact (map_mul b _ _).symm.trans ((congrArg b
    (specializationRep_frobenius 69 Δ good A hA 2 hne σ hσ u)).trans (map_mul b _ _))

theorem order_dvd :
    Nat.card (Analytic.Aut (gammaDelta 69 Δ)) ∣ 40 * 40 := by
  have htame : ¬ 41 ∣ Nat.card (Analytic.Aut (gammaDelta 69 Δ)) := by
    have hm := OpusFour.TgapBases.X0_69
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨41, by decide⟩
  change A.LiesOverPrime 41 at hA
  have : CharP (ResidueField A) 41 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  let : Fact (Nat.Prime (40 + 1)) := ⟨by decide⟩
  let : CharP (ResidueField A) (40 + 1) := inferInstanceAs (CharP (ResidueField A) 41)
  exact order_of_count (q := 40) A hA good htame (fixed41 A hA σ hσ) (rational_places A hA σ hσ)

end P41

end
end Paper60.X69

#print axioms Paper60.X69.P17.fixed17
#print axioms Paper60.X69.P41.fixed41
#print axioms Paper60.X69.P17.order_dvd
#print axioms Paper60.X69.P41.order_dvd
