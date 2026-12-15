import TauCeti.NumberTheory.ModularForms.Newforms.OldAtPrime
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Petersson.AtkinLehner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise ComplexConjugate
open TauCeti CuspForm

namespace Paper60.CMBridgeWork.IdealCharacters
noncomputable section

variable {M p L : ℕ} [NeZero M] [NeZero p]

omit [NeZero M] in
private lemma principal_translate (α : SL(2, ℤ))
    (g : CuspForm ((Gamma M).map (mapGL ℝ)) 2) :
    ∃ G : CuspForm ((Gamma M).map (mapGL ℝ)) 2, ⇑G = ⇑g ∣[(2 : ℤ)] α := by
  have h : (Gamma M).map (mapGL ℝ) ≤
      ConjAct.toConjAct (mapGL ℝ α)⁻¹ • (Gamma M).map (mapGL ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
      ConjAct.toConjAct_smul]
    exact ⟨α * x * α⁻¹, (Gamma_normal M).conj_mem _ hx α, by simp⟩
  refine ⟨CuspForm.restrict h (CuspForm.translate g (mapGL ℝ α)), ?_⟩
  rw [CuspForm.coe_restrict, CuspForm.coe_translate, ModularForm.SL_slash]
  rfl

private lemma principal_orthogonal (f g : CuspForm ((Gamma M).map (mapGL ℝ)) 2)
    (hf : ∀ j : ℕ, ⇑f ∣[(2 : ℤ)] (ModularGroup.T ^ (j : ℤ)) = ⇑f)
    (hg : ∀ τ : ℍ, ∑ j ∈ Finset.range p, g ((j : ℝ) +ᵥ τ) = 0) :
    peterssonInnerCosets f g = 0 := by
  choose G hG using fun j : ℕ => principal_translate (ModularGroup.T ^ (j : ℤ)) g
  have hzero : ∑ j ∈ Finset.range p, G j = 0 := by
    ext τ
    simp only [FunLike.coe_sum, Finset.sum_apply, hG, ModularForm.slash_T_zpow_apply,
      Int.cast_natCast, hg, zero_apply]
  let P : CuspForm ((Gamma M).map (mapGL ℝ)) 2 →+ ℂ :=
    ⟨⟨peterssonInnerCosets f, peterssonInnerCosets_zero_right f⟩, peterssonInnerCosets_add_right f⟩
  have hinv (j : ℕ) : P (G j) = P g := by
    apply peterssonInnerCosets_slash _ (hf j).symm (hG j)
    rw [Subgroup.withCenter_def]
    apply Subgroup.normalizer_le_normalizer_sup_normal
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top _
  have hx := congrArg P hzero
  simp only [map_sum, hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne p))

private lemma inv_scale_slash (F : ℍ → ℂ) :
    F ∣[(2 : ℤ)] (scaleGL p)⁻¹ =
      (p : ℂ) ^ (1 - (2 : ℤ)) • (fun τ : ℍ => F ((scaleGL p)⁻¹ • τ)) := by
  have he := smul_slash_scaleGL_eq (d := p) (2 : ℤ)
    (fun τ : ℍ => F ((scaleGL p)⁻¹ • τ))
  simp only [inv_smul_smul] at he
  have he' := congrArg (fun t : ℍ → ℂ => t ∣[(2 : ℤ)] (scaleGL p)⁻¹) he
  have hi : 0 < (↑((scaleGL p)⁻¹) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change 0 < (↑(Matrix.GeneralLinearGroup.det (scaleGL p)⁻¹) : ℝ)
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr val_det_scaleGL_pos
  simpa only [ModularForm.smul_slash_of_det_pos _ hi, ← SlashAction.slash_mul, mul_inv_cancel,
    SlashAction.slash_one] using he'.symm

private lemma levelRaise_orthogonal (h : p * L = M)
    (φ : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2)
    (F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hF : ∀ τ : ℍ, ∑ j ∈ Finset.range p, F (((j : ℝ) / p) +ᵥ τ) = 0) :
    peterssonInnerCosets
      (CuspForm.levelRaise p (Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_of_eq h)) φ) F = 0 := by
  rw [peterssonInnerCosets_levelRaise_eq_zero_iff (hqM := dvd_of_eq h)]
  let i := Subgroup.map_mono (f := mapGL ℝ) (Gamma_le_gamma1Conj (q := p) (N := M))
  have hn : (Gamma (p * M)).withCenter.relIndex (gamma1Conj p M).withCenter ≠ 0 :=
    Subgroup.index_ne_zero (H := (Gamma (p * M)).withCenter.comap
      (gamma1Conj p M).withCenter.subtype)
  refine (mul_eq_zero.mp ?_).resolve_left (Nat.cast_ne_zero.mpr hn)
  rw [← peterssonInnerCosets_restrict_restrict i]
  apply principal_orthogonal (p := p)
  · intro j
    rw [CuspForm.coe_restrict, CuspForm.coe_restrict, ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq φ _
      (Subgroup.mem_map.mpr ⟨_, T_zpow_mem_Gamma1 L (j : ℤ), rfl⟩)
  · intro τ
    simp only [CuspForm.coe_restrict, CuspForm.coe_translate, inv_scale_slash,
      Pi.smul_apply, smul_eq_mul, inv_scaleGL_smul_vadd, ← Finset.mul_sum, hF, mul_zero]

omit [NeZero p] in
/-- Vanishing of both finite translation sums implies local newness, including at a
prime dividing the level to higher order. The two sums annihilate respectively the
second degeneracy image and its Fricke transform. -/
theorem newAt_of_translate_sums_zero (hp : p.Prime)
    {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2}
    (hF : ∀ τ : ℍ, ∑ j ∈ Finset.range p, F (((j : ℝ) / p) +ᵥ τ) = 0)
    (hW : ∀ τ : ℍ, ∑ j ∈ Finset.range p,
      (frickeOperatorCusp 2 F) (((j : ℝ) / p) +ᵥ τ) = 0) :
    F ∈ cuspFormsNewAt M 2 p := by
  by_cases hd : p ∣ M
  · obtain ⟨L, h⟩ := hd
    have : NeZero L := NeZero.of_dvd (Dvd.intro_left p h.symm)
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [cuspFormsNewAt_def, CuspForm.mem_peterssonOrthogonal_iff_le_ker]
    refine cuspFormsOldAt_le_of_prime hp h.symm (fun φ => ?_) (fun φ => ?_) <;>
      rw [LinearMap.mem_ker, CuspForm.peterssonInnerCosetsₛₗ_apply_apply,
        ← peterssonInnerCosets_conj_symm]
    · have h₁ : 1 * L ∣ M := by rw [one_mul]; exact Dvd.intro_left p h.symm
      have hw := peterssonInnerCosets_frickeOperatorCusp 2
        (CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₁) φ) F
      rw [frickeOperatorCusp_levelRaise (e := p) (by simpa only [one_mul] using h.symm)
          _ (Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_of_eq h.symm)),
        peterssonInnerCosets_smul_left, levelRaise_orthogonal h.symm _ _ hW,
        CuspForm.levelRaise_one] at hw
      simp only [sub_self, zpow_zero, one_mul, mul_zero] at hw
      rw [← hw, map_zero]
    · rw [levelRaise_orthogonal h.symm _ _ hF, map_zero]
  · rw [cuspFormsNewAt_eq_top hd]
    exact Submodule.mem_top

end
end Paper60.CMBridgeWork.IdealCharacters
