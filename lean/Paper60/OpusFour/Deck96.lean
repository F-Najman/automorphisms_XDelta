import Paper60.OpusFour.Cover96
import Paper60.OpusFour.IndexTwoDescent

/-! # The deck involution of `X₀(96) → X₀(48)`

`Γ₀(96)` has index two in `Γ₀(48)` (projectively, `Cover96.relIndex`), so `Γ₀(48)` normalizes
it (`le_normalizer`). The matrix `M = [[1, 0], [48, 1]] ∈ Γ₀(48) \ Γ₀(96)` therefore induces an
automorphism `deck96` of `X₀(96)` over `X₀(48)` (`deck96_over`), which is modular, not the
identity (`deck96_ne_one`) and an involution (`deck96_sq`, since `M² ∈ Γ₀(96)`).

This is the deck part of item X96a. The lifting subgroup and the normality of the deck
transformation in `Aut(X₀(96))` are not treated. -/

namespace Paper60.OpusFour.Cover96

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Paper60.Analytic
open scoped MatrixGroups

noncomputable section

/-- **`Γ₀(48)` normalizes `Γ₀(96)`.** -/
theorem le_normalizer : Γ48 ≤ Subgroup.normalizer (Γ96 : Set PSL(2, ℝ)) := by
  intro g hg
  have hN : (Γ96.subgroupOf Γ48).Normal := Subgroup.normal_of_index_eq_two relIndex
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have := hN.conj_mem ⟨h, coverLe hh⟩ (Subgroup.mem_subgroupOf.mpr hh) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.mp this
  · intro hh
    have := hN.conj_mem ⟨g * h * g⁻¹, coverLe hh⟩ (Subgroup.mem_subgroupOf.mpr hh)
      ⟨g⁻¹, Γ48.inv_mem hg⟩
    have h' := Subgroup.mem_subgroupOf.mp this
    simpa [mul_assoc] using h'

/-- `M = [[1, 0], [48, 1]]`. -/
def M : SL(2, ℤ) := ⟨!![1, 0; 48, 1], by norm_num [Matrix.det_fin_two_of]⟩

theorem M_mem48 : M ∈ gammaDelta 48 ⊤ := by
  rw [← full_level, Gamma0_mem]
  change ((48 : ℤ) : ZMod 48) = 0
  decide

theorem M_not_mem96 : sl2zToPSL2R M ∉ Γ96 := by
  intro h
  have h' := IndexTwoDescent.mem_of_map_mem (Subgroup.mem_top _) h
  rw [← full_level, Gamma0_mem] at h'
  change ((48 : ℤ) : ZMod 96) = 0 at h'
  exact absurd h' (by decide)

theorem M_mem : sl2zToPSL2R M ∈ Γ48 := Subgroup.mem_map_of_mem _ M_mem48

/-- `M` as an element of the normalizer of `Γ₀(96)`. -/
def gM : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ)) := ⟨sl2zToPSL2R M, le_normalizer M_mem⟩

/-- **The deck transformation of `X₀(96) → X₀(48)`.** -/
def deck96 : Analytic.Aut (gammaDelta 96 ⊤) := normalizerAut gM

theorem deck96_isModular : IsModular deck96 := normalizerAut_isModular gM

/-- **`deck96` lies over `X₀(48)`.** -/
theorem deck96_over (x : Analytic.Curve (gammaDelta 96 ⊤)) : proj (deck96 x) = proj x := by
  have hD := Subgroup.conjAct_pointwise_smul_eq_self gM.property
  have hM : (gM : PSL(2, ℝ)) ∈ Γ48 := M_mem
  have hE := Subgroup.conjAct_pointwise_smul_eq_self (Γ48.le_normalizer hM)
  change Subgroup.compactifiedQuotientMap coverLe (Subgroup.compactifiedQuotientConj hD x) = _
  rw [Subgroup.compactifiedQuotientMap_compactifiedQuotientConj hD hE coverLe coverLe,
    Subgroup.compactifiedQuotientConj_of_mem hM hE]
  rfl

theorem normalizerAut_one :
    normalizerAut (H := gammaDelta 96 ⊤) (1 : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ))) = 1 := by
  apply Diffeomorph.ext
  intro x
  have hD := Subgroup.conjAct_pointwise_smul_eq_self
    (1 : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ))).property
  change Subgroup.compactifiedQuotientConj hD x = x
  rw [Subgroup.compactifiedQuotientConj_of_mem Γ96.one_mem hD]
  rfl

/-- **`deck96` is not the identity.** -/
theorem deck96_ne_one : deck96 ≠ 1 := by
  intro h
  have h1 : normalizerAut gM = normalizerAut (H := gammaDelta 96 ⊤) 1 :=
    h.trans normalizerAut_one.symm
  rw [normalizerAut_eq_iff, QuotientGroup.eq] at h1
  have h2 : ((gM : PSL(2, ℝ)))⁻¹ * 1 ∈ Γ96 := h1
  rw [mul_one] at h2
  have h3 := Γ96.inv_mem h2
  rw [inv_inv] at h3
  exact M_not_mem96 h3

theorem normalizerAut_mul (a b : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ))) :
    normalizerAut (H := gammaDelta 96 ⊤) (a * b) =
      normalizerAut (H := gammaDelta 96 ⊤) a * normalizerAut (H := gammaDelta 96 ⊤) b := by
  apply Diffeomorph.ext
  intro x
  have ha := Subgroup.conjAct_pointwise_smul_eq_self a.2
  have hb := Subgroup.conjAct_pointwise_smul_eq_self b.2
  have hab := Subgroup.conjAct_pointwise_smul_eq_self (a * b).2
  change Subgroup.compactifiedQuotientConj hab x =
    Subgroup.compactifiedQuotientConj ha (Subgroup.compactifiedQuotientConj hb x)
  rw [← Subgroup.compactifiedQuotientConj_comp hb ha]
  rfl

/-- `M² = [[1, 0], [96, 1]] ∈ Γ₀(96)`. -/
theorem M_sq_mem96 : sl2zToPSL2R (M * M) ∈ Γ96 := by
  refine Subgroup.mem_map_of_mem _ ?_
  rw [← full_level, Gamma0_mem]
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  decide

/-- **`deck96` is an involution.** -/
theorem deck96_sq : deck96 * deck96 = 1 := by
  rw [deck96, ← normalizerAut_mul, ← normalizerAut_one, normalizerAut_eq_iff, QuotientGroup.eq]
  change ((gM : PSL(2, ℝ)) * gM)⁻¹ * 1 ∈ Γ96
  rw [mul_one]
  apply Γ96.inv_mem
  have : (gM : PSL(2, ℝ)) * gM = sl2zToPSL2R (M * M) := (map_mul _ _ _).symm
  rw [this]
  exact M_sq_mem96

end

end Paper60.OpusFour.Cover96

#print axioms Paper60.OpusFour.Cover96.le_normalizer
#print axioms Paper60.OpusFour.Cover96.deck96_over
#print axioms Paper60.OpusFour.Cover96.deck96_ne_one
#print axioms Paper60.OpusFour.Cover96.deck96_isModular
#print axioms Paper60.OpusFour.Cover96.deck96_sq
