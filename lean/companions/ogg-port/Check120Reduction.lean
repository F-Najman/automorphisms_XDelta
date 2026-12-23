import Check120Spectrum
import Check120Tate
import Check84Stab
import CheckFourierClassification
import Paper60.OpusFour.TgapBases

/-! # Two divisibility bounds for X₀(120)

Every candidate order is prime to 127 and 149. Once Frobenius commutation
holds at each prime, the tangent character bounds every point stabilizer
and the orbit counts give two divisibilities for the full group. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.X120

open ModularCurve AlgebraicCurve IsLocalRing Paper60.Specialization OggPort
open scoped TensorProduct
noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Δ" => (⊤ : Subgroup (ZMod 120)ˣ)
local notation "Γ" => CohCarrier.GammaH 120 Δ
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 120 Δ)
local notation "Fa" => xHFunctionFieldBar 120 Δ
local notation "Ga" => (Fa ≃ₐ[Qb] Fa)

section Count

variable {q n : ℕ} [Fact (Nat.Prime (q+1))]
  (A : ValuationSubring Qb) (hA : A.LiesOverPrime (q+1))
  [CharP (ResidueField A) (q+1)] [IsAlgClosed (ResidueField A)]
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "Fr" => qExpArithFrobC (q+1) k Γ

include hA in
private theorem order_of_count (good : ¬ (q+1) ∣ 120)
    (htame : ¬ (q+1) ∣ Nat.card (Analytic.Aut (gammaDelta 120 Δ)))
    (hfix : ∀ g : X ≃ₐ[k] X, specialConj Fr g = g)
    (hn : Nat.card {v : Place k X // Fr • v = v} = n) :
    Nat.card (Analytic.Aut (gammaDelta 120 Δ)) ∣ n * q := by
  have genus_ge := P127.genus_ge
  let : Finite Ga := finite_fourierAut 120 Δ genus_ge
  let : IsCurveOver k X := by
    obtain ⟨⟨x, ht, hfin⟩, _⟩ :=
      exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd 120 Δ good A hA
    let : FiniteDimensional (IntermediateField.adjoin k ({(x : X)} : Set X)) X := hfin
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have he := card_fourierAut_eq_analytic 120 Δ genus_ge
  have ht : (Nat.card Ga : k) ≠ 0 := by
    rw [he, Ne, CharP.cast_eq_zero_iff k (q+1)]
    exact htame
  rw [← he]
  refine card_dvd_fixed_mul Ga _ (specialization_injective 120 Δ good A hA genus_ge)
    Fr (fun a => baseAut_qExpArithFrobC_apply (q+1) k Γ a) ?_ hn ht
  intro g x
  have hc := specialConj_mul Fr (specialization 120 Δ good A hA
    (by rw [genusFF_eq_analyticGenus, OpusFour.Unramified120.base_genus]; decide) g)
  rw [hfix] at hc
  exact congrArg (fun u => SemilinearAut.toRingAut u x) hc.symm

end Count

namespace P127

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩
private theorem good : ¬ 127 ∣ 120 := by decide
private theorem hne : 2 ≠ (127 : ℕ) := by decide
private theorem large : 2 * Analytic.genus (gammaDelta 120 Δ) ≤ 127 := by
  rw [OpusFour.Unramified120.base_genus]
  decide

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 127)
  [CharP (ResidueField A) 127] [IsAlgClosed (ResidueField A)]
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 127)
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "G" => (X ≃ₐ[k] X)
local notation "Fr" => qExpArithFrobC 127 k Γ
local notation "ρ" => specializationRep 120 Δ good A hA 2 hne
local notation "F" => TateRealization.frob 120 Δ 2 σ

include hA hσ in
theorem fixed127 (g : G) : specialConj Fr g = g := by
  let : Finite G := finite_special_aut 120 Δ good genus_ge large k
  let : FiniteDimensional ℚ_[2] V := finiteV
  have hf : Function.Injective ρ := by
    apply specializationRep_injective
    exact special_tate_faithful_of_large 120 Δ good genus_ge k 2
      (mt (CharP.cast_eq_zero_iff k 127 2).mp (by decide)) large
  let K := AlgebraicClosure ℚ_[2]
  let b := Module.End.baseChangeHom ℚ_[2] K V
  have hi : Function.Injective b := LinearMap.baseChangeHom_injective ℚ_[2] V K
  have hq := congrArg b (frob_quad A hA σ hσ)
  have hc := congrArg b (quintic X120Hecke.ann_T127)
  simp only [map_add, map_sub, map_pow, map_mul, map_zero, map_ofNat] at hq hc
  have hFH : Commute F H := TateRealization.frob_commutes 120 Δ 2 σ _
  refine fixed_of_hecke127 (b F) (b H) (b.toMonoidHom.comp ρ) (specialConj Fr)
    (hFH.map b) hq hc (hi.comp hf) ?_ g
  intro u
  exact (map_mul b _ _).symm.trans ((congrArg b
    (specializationRep_frobenius 120 Δ good A hA 2 hne σ hσ u)).trans (map_mul b _ _))

theorem order_dvd :
    Nat.card (Analytic.Aut (gammaDelta 120 Δ)) ∣ 144 * 126 := by
  have htame : ¬ 127 ∣ Nat.card (Analytic.Aut (gammaDelta 120 Δ)) := by
    have hm := OpusFour.TgapBases.X0_120
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨127, by decide⟩
  change A.LiesOverPrime 127 at hA
  have : CharP (ResidueField A) 127 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  let : Fact (Nat.Prime (126 + 1)) := ⟨by decide⟩
  let : CharP (ResidueField A) (126 + 1) := inferInstanceAs (CharP (ResidueField A) 127)
  exact order_of_count (q := 126) A hA good htame (fixed127 A hA σ hσ) (rational_places A hA σ hσ)

end P127

namespace P149

local instance : Fact (Nat.Prime 149) := ⟨by decide⟩
private theorem good : ¬ 149 ∣ 120 := by decide
private theorem hne : 2 ≠ (149 : ℕ) := by decide
private theorem large : 2 * Analytic.genus (gammaDelta 120 Δ) ≤ 149 := by
  rw [OpusFour.Unramified120.base_genus]
  decide

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 149)
  [CharP (ResidueField A) 149] [IsAlgClosed (ResidueField A)]
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 149)
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "G" => (X ≃ₐ[k] X)
local notation "Fr" => qExpArithFrobC 149 k Γ
local notation "ρ" => specializationRep 120 Δ good A hA 2 hne
local notation "F" => TateRealization.frob 120 Δ 2 σ

include hA hσ in
theorem fixed149 (g : G) : specialConj Fr g = g := by
  let : Finite G := finite_special_aut 120 Δ good genus_ge large k
  let : FiniteDimensional ℚ_[2] V := finiteV
  have hf : Function.Injective ρ := by
    apply specializationRep_injective
    exact special_tate_faithful_of_large 120 Δ good genus_ge k 2
      (mt (CharP.cast_eq_zero_iff k 149 2).mp (by decide)) large
  let K := AlgebraicClosure ℚ_[2]
  let b := Module.End.baseChangeHom ℚ_[2] K V
  have hi : Function.Injective b := LinearMap.baseChangeHom_injective ℚ_[2] V K
  have hq := congrArg b (frob_quad A hA σ hσ)
  have hc := congrArg b (quartic X120Hecke.ann_T149)
  simp only [map_add, map_sub, map_pow, map_mul, map_zero, map_ofNat] at hq hc
  have hFH : Commute F H := TateRealization.frob_commutes 120 Δ 2 σ _
  refine fixed_of_hecke149 (b F) (b H) (b.toMonoidHom.comp ρ) (specialConj Fr)
    (hFH.map b) hq hc (hi.comp hf) ?_ g
  intro u
  exact (map_mul b _ _).symm.trans ((congrArg b
    (specializationRep_frobenius 120 Δ good A hA 2 hne σ hσ u)).trans (map_mul b _ _))

theorem order_dvd :
    Nat.card (Analytic.Aut (gammaDelta 120 Δ)) ∣ 112 * 148 := by
  have htame : ¬ 149 ∣ Nat.card (Analytic.Aut (gammaDelta 120 Δ)) := by
    have hm := OpusFour.TgapBases.X0_120
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨149, by decide⟩
  change A.LiesOverPrime 149 at hA
  have : CharP (ResidueField A) 149 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  let : Fact (Nat.Prime (148 + 1)) := ⟨by decide⟩
  let : CharP (ResidueField A) (148 + 1) := inferInstanceAs (CharP (ResidueField A) 149)
  exact order_of_count (q := 148) A hA good htame (fixed149 A hA σ hσ) (rational_places A hA σ hσ)

end P149

end
end Paper60.X120

#print axioms Paper60.X120.P127.fixed127
#print axioms Paper60.X120.P149.fixed149
#print axioms Paper60.X120.P127.order_dvd
#print axioms Paper60.X120.P149.order_dvd
