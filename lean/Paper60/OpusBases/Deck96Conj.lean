import Paper60.OpusFour.Deck96
import Paper60.ClaudeWork.Corollary105
import NormalizerLean.AtkinLehner
import NormalizerLean.RelBasic

/-! # The Fricke conjugate of the deck involution of `X₀(96) → X₀(48)`

`deck96` is induced by `M = [[1, 0], [48, 1]]` (`OpusFour.Cover96`). The normalized Fricke
involution `W = (1/√96)·[[0, −1], [96, 0]]` satisfies `W M W⁻¹ = [[1, −1/2], [0, 1]] = T⁻¹`, where `T`
is translation by `1/2` (`conj_SL`). Both `W` and `T` normalize `Γ₀(96)`
(`NormalizerLean.isAtkinLehner_mem_normalizer'`, `NormalizerLean.S_mem_normalizer'`, since
`2 ∣ 24 and 2² ∣ 96`). Hence

* `fricke_conj_deck`: the Fricke conjugate of `deck96` is the modular involution `half` induced
  by `T` (`T² ∈ Γ₀(96)`, so `T⁻¹` and `T` induce the same automorphism);
* `deck96_ne_half`: `deck96 ≠ half`, since `M⁻¹T = [[1, 1/2], [−48, −23]]` is not `±` an integral
  matrix.

So the deck subgroup `{1, deck96}` is not normal in the modular group of `X₀(96)` (`not_normal`).
Descent along `X₀(96) → X₀(48)` therefore applies only to the centralizer of `deck96`. -/

namespace Paper60.OpusBases.Deck96Conj

open Paper60.OpusFour.Cover96 Paper60.Analytic
open NormalizerLean hiding projSL
open scoped MatrixGroups

noncomputable section

/-- The projection `SL₂(ℝ) → PSL₂(ℝ)`. -/
abbrev pr := Paper60.ClaudeWork.DescentCorollaries.projSL

/-- `M` in `SL₂(ℝ)`. -/
abbrev Mr : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M

theorem h96 : (96 : ℕ) ≠ 0 := by norm_num

/-- The normalized Fricke involution at `96`. -/
abbrev W : SL(2, ℝ) := fricke 96 h96

/-- Translation by `1/2`. -/
abbrev T : SL(2, ℝ) := S 2

theorem coe_Mr : ((Mr : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 48, 1] := by
  change (Int.castRingHom ℝ).mapMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M]

/-- **`W M W⁻¹ = T⁻¹`** in `SL₂(ℝ)`. -/
theorem conj_SL : W * Mr * W⁻¹ = T⁻¹ := by
  have hs : (Real.sqrt 96) * (Real.sqrt 96) = 96 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 96 ≠ 0 := by positivity
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_fricke,
    coe_Mr, coe_S]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;>
    field_simp <;> nlinarith [hs]

theorem W_mem : W ∈ Subgroup.normalizer (gammaDeltaReal 96 ⊤ : Set SL(2, ℝ)) := by
  rw [Paper60.ClaudeWork.Corollary105.gammaDeltaReal_top]
  exact isAtkinLehner_mem_normalizer' (dvd_refl 96) (fricke_isAtkinLehner 96 h96)

theorem T_mem : T ∈ Subgroup.normalizer (gammaDeltaReal 96 ⊤ : Set SL(2, ℝ)) := by
  rw [Paper60.ClaudeWork.Corollary105.gammaDeltaReal_top]
  exact S_mem_normalizer' (dvd_hPart_iff (by norm_num) (by norm_num) (by norm_num))

/-- The Fricke involution as a normalizing element of `Γ₀(96)` in `PSL₂(ℝ)`. -/
def wP : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ)) := ⟨pr W, Paper60.ClaudeWork.DescentCorollaries.proj_mem_normalizer 96 ⊤ W W_mem⟩

/-- Translation by `1/2` as a normalizing element. -/
def tP : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ)) := ⟨pr T, Paper60.ClaudeWork.DescentCorollaries.proj_mem_normalizer 96 ⊤ T T_mem⟩

/-- The modular involution `τ ↦ τ + 1/2` of `X₀(96)`. -/
def half : Analytic.Aut (gammaDelta 96 ⊤) := normalizerAut tP

theorem half_isModular : IsModular half := normalizerAut_isModular tP

theorem gM_eq : ((gM : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ))) : PSL(2, ℝ)) = pr Mr := rfl

theorem conj_normalizer : wP * gM * wP⁻¹ = tP⁻¹ := by
  apply Subtype.ext
  change pr W * pr Mr * (pr W)⁻¹ = (pr T)⁻¹
  rw [show (pr T)⁻¹ = pr T⁻¹ from (map_inv pr T).symm, ← conj_SL, map_mul, map_mul, map_inv]

theorem normalizerAut_inv (a : Subgroup.normalizer (Γ96 : Set PSL(2, ℝ))) :
    normalizerAut (H := gammaDelta 96 ⊤) a⁻¹ = (normalizerAut (H := gammaDelta 96 ⊤) a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← normalizerAut_mul, inv_mul_cancel, normalizerAut_one]

/-- `T² = [[1, 1], [0, 1]] ∈ Γ₀(96)`. -/
theorem T_sq_mem : (pr T) * (pr T) ∈ Γ96 := by
  rw [← map_mul]
  have hT : T * T = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_S]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
    norm_num
  rw [hT]
  change sl2zToPSL2R ModularGroup.T ∈ Γ96
  refine Subgroup.mem_map_of_mem _ ?_
  rw [← full_level, CongruenceSubgroup.Gamma0_mem]
  simp [ModularGroup.coe_T]

theorem half_eq_inv : normalizerAut (H := gammaDelta 96 ⊤) tP⁻¹ = half := by
  rw [half, normalizerAut_eq_iff, QuotientGroup.eq]
  change ((pr T)⁻¹)⁻¹ * pr T ∈ Γ96
  rw [inv_inv]
  exact T_sq_mem

/-- **The Fricke conjugate of `deck96` is translation by `1/2`.** -/
theorem fricke_conj_deck :
    normalizerAut wP * deck96 * (normalizerAut wP)⁻¹ = half := by
  rw [deck96, ← normalizerAut_inv, ← normalizerAut_mul, ← normalizerAut_mul, conj_normalizer,
    half_eq_inv]

/-- **`deck96` and its Fricke conjugate are different automorphisms.** -/
theorem deck96_ne_half : deck96 ≠ half := by
  intro h
  rw [deck96, half, normalizerAut_eq_iff, QuotientGroup.eq] at h
  change (pr Mr)⁻¹ * pr T ∈ Γ96 at h
  rw [← map_inv, ← map_mul] at h
  change pr (Mr⁻¹ * T) ∈ projectiveGroup (gammaDelta 96 ⊤) at h
  rw [← Paper60.ClaudeWork.DescentCorollaries.map_gammaDeltaReal] at h
  obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp h
  obtain ⟨γ, -, rfl⟩ := Subgroup.mem_map.mp hg
  have hc := QuotientGroup.eq.mp he
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with h1 | h1
  · have h2 := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
      (eq_of_inv_mul_eq_one h1)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_Mr, coe_S] at h2
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] at h2
    have h3 : (2 : ℝ) * (γ 0 1 : ℝ) = 1 := by rw [h2]; norm_num
    have h4 : (2 : ℤ) * γ 0 1 = 1 := by exact_mod_cast h3
    omega
  · have h1' : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹ * (Mr⁻¹ * T) = -1 := h1
    have h1'' : Mr⁻¹ * T = -(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) := by
      rw [← mul_neg_one, ← h1', mul_inv_cancel_left]
    have h2 := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h1''
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_Mr, coe_S,
      Matrix.SpecialLinearGroup.coe_neg] at h2
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] at h2
    have h3 : (2 : ℝ) * (γ 0 1 : ℝ) = -1 := by linear_combination 2 * h2
    have h4 : (2 : ℤ) * γ 0 1 = -1 := by exact_mod_cast h3
    omega

/-- **The deck subgroup is not normal in the modular group:** conjugation by a modular
automorphism moves `deck96` to a different automorphism. -/
theorem not_normal :
    ∃ w : Analytic.Aut (gammaDelta 96 ⊤), IsModular w ∧ w * deck96 * w⁻¹ ≠ deck96 :=
  ⟨normalizerAut wP, normalizerAut_isModular wP, by
    rw [fricke_conj_deck]
    exact fun h ↦ deck96_ne_half h.symm⟩

end

end Paper60.OpusBases.Deck96Conj

#print axioms Paper60.OpusBases.Deck96Conj.conj_SL
#print axioms Paper60.OpusBases.Deck96Conj.fricke_conj_deck
#print axioms Paper60.OpusBases.Deck96Conj.deck96_ne_half
#print axioms Paper60.OpusBases.Deck96Conj.not_normal
