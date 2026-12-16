import CheckRealTwistSetup
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Twist.Basic
import Theorems.Thm_ModularCurve_exists_hasEquivariantPrimitiveOf

/-! # Plus periods of paired translates of a cusp form -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.RealTwist

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open UpperHalfPlane CongruenceSubgroup ModularCurve
open scoped MatrixGroups ModularForm Pointwise Topology

noncomputable section

private theorem translate_level (N w : ℕ) (a : ℤ) :
    (Gamma1 (N * w ^ 2)).map (mapGL ℝ) ≤
      ConjAct.toConjAct (upperRightHom ((a : ℝ) / w))⁻¹ • (Gamma1 N).map (mapGL ℝ) :=
  TauCeti.Gamma1_map_le_conjAct_upperRightHom
    (show N * w ∣ N * w ^ 2 from ⟨w, by ring⟩)
    (show w * w ∣ N * w ^ 2 from ⟨N, by ring⟩) a

private theorem exists_translate_conj {N w : ℕ} (a : ℤ) (γ : Gamma1 (N * w ^ 2)) :
    ∃ δ : Gamma1 N, upperRightHom ((a : ℝ) / w) * mapGL ℝ γ.val =
      mapGL ℝ δ.val * upperRightHom ((a : ℝ) / w) := by
  have h := translate_level N w a ⟨γ.val, γ.property, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul] at h
  obtain ⟨δ, hδ, heq⟩ := h
  exact ⟨⟨δ, hδ⟩, (mul_inv_eq_iff_eq_mul.mp heq.symm)⟩

private theorem translation_smul_eq {s : ℝ} {γ δ : SL(2, ℤ)}
    (h : upperRightHom s * mapGL ℝ γ = mapGL ℝ δ * upperRightHom s) (z : ℍ) :
    s +ᵥ (γ • z) = δ • (s +ᵥ z) := by
  rw [ModularGroup.sl_moeb γ, ModularGroup.sl_moeb δ,
    ← TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul,
    ← TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul _ z, ← mul_smul, ← mul_smul]
  change ((upperRightHom s * mapGL ℝ γ) : GL (Fin 2) ℝ) • z =
    (mapGL ℝ δ * upperRightHom s) • z
  rw [h]

private theorem reflect_mul_J {N : ℕ} [NeZero N] (γ : Gamma1 N) :
    mapGL ℝ (reflect γ).val * UpperHalfPlane.J = UpperHalfPlane.J * mapGL ℝ γ.val := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix,
      SpecialLinearGroup.map_apply_coe, reflect, algebraMap_int_eq]

private theorem translation_mul_J (s : ℝ) :
    upperRightHom s * UpperHalfPlane.J = UpperHalfPlane.J * upperRightHom (-s) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem reflect_translate_conj {N L : ℕ} [NeZero N] [NeZero L]
    {s : ℝ} {γ : Gamma1 L} {δ : Gamma1 N}
    (h : upperRightHom s * mapGL ℝ γ.val = mapGL ℝ δ.val * upperRightHom s) :
    upperRightHom (-s) * mapGL ℝ (reflect γ).val =
      mapGL ℝ (reflect δ).val * upperRightHom (-s) := by
  apply mul_right_cancel (b := UpperHalfPlane.J)
  calc
    (upperRightHom (-s) * mapGL ℝ (reflect γ).val) * UpperHalfPlane.J =
        UpperHalfPlane.J * (upperRightHom s * mapGL ℝ γ.val) := by
      rw [mul_assoc, reflect_mul_J, ← mul_assoc, translation_mul_J, mul_assoc, neg_neg]
    _ = UpperHalfPlane.J * (mapGL ℝ δ.val * upperRightHom s) := by rw [h]
    _ = (mapGL ℝ (reflect δ).val * upperRightHom (-s)) * UpperHalfPlane.J := by
      calc
        UpperHalfPlane.J * (mapGL ℝ δ.val * upperRightHom s) =
            (mapGL ℝ (reflect δ).val * UpperHalfPlane.J) * upperRightHom s := by
          rw [reflect_mul_J, mul_assoc]
        _ = _ := by simp only [mul_assoc, translation_mul_J, neg_neg]

private theorem hasDerivAt_translate
    {F : ℍ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) ↑z) (s : ℝ) (z : ℍ) :
    HasDerivAt ((fun u : ℍ => F (s +ᵥ u)) ∘ ofComplex) (f (s +ᵥ z)) ↑z := by
  have hd : HasDerivAt (fun x : ℂ => ↑s + x) 1 (z : ℂ) :=
    (hasDerivAt_id (z : ℂ)).const_add (s : ℂ)
  have hc := (hF (s +ᵥ z)).comp_of_eq (z : ℂ) hd (coe_vadd s z).symm
  rw [mul_one] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with x hx
  have hx' : 0 < (s + x : ℂ).im := by simpa using hx
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hx, ofComplex_apply_of_im_pos hx']
  congr 1

private theorem primitive_sub_eq {F G : ℍ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) ↑z)
    (hG : ∀ z : ℍ, HasDerivAt (G ∘ ofComplex) (f z) ↑z) (z w : ℍ) :
    F z - F w = G z - G w := by
  let D : ℂ → ℂ := fun x => F (ofComplex x) - G (ofComplex x)
  have hD (x : ℂ) (hx : x ∈ upperHalfPlaneSet) : HasDerivAt D 0 x := by
    have hd := (hF ⟨x, hx⟩).sub (hG ⟨x, hx⟩)
    rw [sub_self] at hd
    exact hd
  have h := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hD x hx).deriv) z.im_pos w.im_pos
  simp only [D, ofComplex_apply] at h
  linear_combination h

private theorem symmTranslate_period {N L : ℕ} [NeZero N] [NeZero L]
    (f : CuspForm (Gamma1 N) 2) (g : CuspForm (Gamma1 L) 2) (s : ℝ)
    (hg : ∀ z, g z = f (s +ᵥ z) + f (-s +ᵥ z))
    (γ : Gamma1 L) (δ δ' : Gamma1 N)
    (hδ : upperRightHom s * mapGL ℝ γ.val = mapGL ℝ δ.val * upperRightHom s)
    (hδ' : upperRightHom (-s) * mapGL ℝ γ.val = mapGL ℝ δ'.val * upperRightHom (-s)) :
    periodMapOf (Gamma1 L) g (Additive.ofMul γ) =
      periodMapOf (Gamma1 N) f (Additive.ofMul δ) +
        periodMapOf (Gamma1 N) f (Additive.ofMul δ') := by
  obtain ⟨F₀, hF₀⟩ := exists_hasEquivariantPrimitiveOf (Gamma1 N) f
  obtain ⟨F, hF, hpF⟩ := periodMapOf_def (Gamma1 N) f hF₀
  obtain ⟨G₀, hG₀⟩ := exists_hasEquivariantPrimitiveOf (Gamma1 L) g
  obtain ⟨G, hG, hpG⟩ := periodMapOf_def (Gamma1 L) g hG₀
  let H : ℍ → ℂ := fun z => F (s +ᵥ z) + F (-s +ᵥ z)
  have hH (z : ℍ) : HasDerivAt (H ∘ ofComplex) (g z) ↑z := by
    rw [hg]
    exact (hasDerivAt_translate hF.1 s z).add (hasDerivAt_translate hF.1 (-s) z)
  rw [hpG, hpF, Period.IsEquivariantPrimitive.periodHom_apply,
    Period.IsEquivariantPrimitive.periodHom_apply, Period.IsEquivariantPrimitive.periodHom_apply,
    ← hG.2.2.1.sub_eq_period γ I, primitive_sub_eq hG.1 hH]
  simp only [H, translation_smul_eq hδ, translation_smul_eq hδ']
  rw [add_sub_add_comm, hF.2.2.1.sub_eq_period, hF.2.2.1.sub_eq_period]

/-- At the refined level (Nw^2), the plus period of the sum of the translates
by (a/w) and (-a/w) is the sum of the plus periods at their conjugates. -/
theorem exists_symmTranslate {N : ℕ} [NeZero N] (w : ℕ) [NeZero w] (a : ℕ) :
    ∃ T : CuspForm (Gamma1 N) 2 → CuspForm (Gamma1 (N * w ^ 2)) 2,
      (∀ f z, T f z = f (((a : ℝ) / w) +ᵥ z) + f ((-((a : ℝ) / w)) +ᵥ z)) ∧
        ∀ γ : Gamma1 (N * w ^ 2), ∃ δ δ' : Gamma1 N, ∀ f,
          plus (T f) γ = plus f δ + plus f δ' := by
  let translate (b : ℤ) (f : CuspForm (Gamma1 N) 2) : CuspForm (Gamma1 (N * w ^ 2)) 2 :=
    CuspForm.restrict (translate_level N w b)
      (CuspForm.translate f (upperRightHom ((b : ℝ) / w)))
  let T (f : CuspForm (Gamma1 N) 2) := translate (a : ℤ) f + translate (-(a : ℤ)) f
  have hT (f : CuspForm (Gamma1 N) 2) (z : ℍ) :
      T f z = f (((a : ℝ) / w) +ᵥ z) + f ((-((a : ℝ) / w)) +ᵥ z) := by
    simp only [T, translate, add_apply, CuspForm.coe_restrict, CuspForm.coe_translate,
      TauCeti.ModularForm.slash_upperRightHom_apply, Int.cast_neg, Int.cast_natCast, neg_div]
  refine ⟨T, hT, ?_⟩
  intro γ
  obtain ⟨δ, hδ⟩ := exists_translate_conj (a : ℤ) γ
  obtain ⟨δ', hδ'⟩ := exists_translate_conj (-(a : ℤ)) γ
  simp only [Int.cast_natCast, Int.cast_neg, neg_div] at hδ hδ'
  have hδr := reflect_translate_conj hδ
  have hδ'r := reflect_translate_conj hδ'
  rw [neg_neg] at hδ'r
  refine ⟨δ, δ', fun f => ?_⟩
  simp only [plus]
  rw [symmTranslate_period f (T f) _ (hT f) γ δ δ' hδ hδ',
    symmTranslate_period f (T f) _ (hT f) (reflect γ) (reflect δ') (reflect δ) hδ'r hδr]
  ac_rfl

#print axioms exists_symmTranslate

end
end Paper60.OggPort.RealTwist
