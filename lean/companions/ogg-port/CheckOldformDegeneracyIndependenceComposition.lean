import CheckOldformDegeneracyGeometry
import Theorems.Thm_AlgebraicCurve_Divisor_pullbackAlong_pullbackAlong

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke.PeriodTate
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

private theorem levelPicardPullback_comp
    {K F E G : Type} [Field K] [Field F] [Field E] [Field G] [Algebra K F] [Algebra K E]
    [Algebra K G] [HasPrincipalDivisors K E] [HasPrincipalDivisors K G]
    (f : F →ₐ[K] E) (g : E →ₐ[K] G) (h : F →ₐ[K] G) (heq : g.comp f = h)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral) (hh : h.toRingHom.IsIntegral)
    (hF : FundamentalIdentityAlong K f hf) (hG : FundamentalIdentityAlong K g hg)
    (hH : FundamentalIdentityAlong K h hh) :
    (Pic0.pullbackAlongHom g hg hG).comp (Pic0.pullbackAlongHom f hf hF) = Pic0.pullbackAlongHom h hh hH := by
  subst h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [AddMonoidHom.comp_apply, Pic0.pullbackAlongHom_mk, Pic0.pullbackAlongHom_mk, Pic0.pullbackAlongHom_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  simp only [Pic0.coe_pullbackAlongDegZeroHom, Divisor.pullbackAlong_pullbackAlong f g hf hg hh]

private theorem levelPicardPullback_congr
    {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    [HasPrincipalDivisors K E] {f g : F →ₐ[K] E} (heq : f = g)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hF : FundamentalIdentityAlong K f hf) (hG : FundamentalIdentityAlong K g hg) :
    Pic0.pullbackAlongHom f hf hF = Pic0.pullbackAlongHom g hg hG := by
  subst g
  rfl

variable {N M P t u : ℕ} [NeZero N] [NeZero M] [NeZero P] [NeZero t] [NeZero u] [NeZero (t * u)]

private theorem degLevelSubst_comp (h₁ : N * t ∣ M) (h₂ : M * u ∣ P) :
    (JOne.degeneracyPullbackPair M P u 1).comp (JOne.degeneracyPullbackPair N M t 1) =
      JOne.degeneracyPullbackPair N P (t * u) 1 := by
  have h₃ : N * (t * u) ∣ P := by
    rw [← mul_assoc]
    exact (Nat.mul_dvd_mul_right h₁ u).trans h₂
  obtain ⟨_, hb₁, ha₁, hs₁, hP₁, hFIa₁, hFIs₁⟩ := JOne.degeneracyPullbackInputs N t M h₁
  obtain ⟨_, hb₂, ha₂, hs₂, hP₂, hFIa₂, hFIs₂⟩ := JOne.degeneracyPullbackInputs M u P h₂
  obtain ⟨_, hb₃, ha₃, hs₃, hP₃, hFIa₃, hFIs₃⟩ := JOne.degeneracyPullbackInputs N (t * u) P h₃
  have := hP₁
  have := hP₂
  have heq : (x1LevelSubstBar ℚbar u h₂).comp (x1LevelSubstBar ℚbar t h₁) =
      x1LevelSubstBar ℚbar (t * u) h₃ := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    rw [AlgHom.comp_apply, coe_x1LevelSubstBar_of _ u h₂ hb₂,
      coe_x1LevelSubstBar_of _ t h₁ hb₁, coe_x1LevelSubstBar_of _ (t * u) h₃ hb₃,
      qExpand_qExpand, qExpand_congr (mul_comm u t)]
  simp only [JOne.degeneracyPullbackPair_eq h₁ hb₁ ha₁ hs₁ hFIa₁ hFIs₁,
    JOne.degeneracyPullbackPair_eq h₂ hb₂ ha₂ hs₂ hFIa₂ hFIs₂,
    JOne.degeneracyPullbackPair_eq h₃ hb₃ ha₃ hs₃ hFIa₃ hFIs₃, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact levelPicardPullback_comp _ _ _ heq hs₁ hs₂ hs₃ hFIs₁ hFIs₂ hFIs₃

omit [NeZero P] [NeZero u] [NeZero (t * u)] in
private theorem degLevelIncl_eq_subst_one (h : N * t ∣ M) :
    JOne.degeneracyPullbackPair N M t 0 = JOne.degeneracyPullbackPair N M 1 1 := by
  have h₁ : N * 1 ∣ M := by rw [mul_one]; exact (dvd_mul_right N t).trans h
  obtain ⟨_, hb, ha, hs, hP, hFIa, hFIs⟩ := JOne.degeneracyPullbackInputs N t M h
  obtain ⟨_, hb₁, ha₁, hs₁, hP₁, hFIa₁, hFIs₁⟩ := JOne.degeneracyPullbackInputs N 1 M h₁
  have := hP
  have heq : x1LevelInclBar ℚbar ((dvd_mul_right N t).trans h) = x1LevelSubstBar ℚbar 1 h₁ := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    rw [coe_x1LevelInclBar, coe_x1LevelSubstBar_of _ 1 h₁ hb₁, qExpand_one_apply]
  simp only [JOne.degeneracyPullbackPair_eq h hb ha hs hFIa hFIs,
    JOne.degeneracyPullbackPair_eq h₁ hb₁ ha₁ hs₁ hFIa₁ hFIs₁, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact levelPicardPullback_congr heq ha hs₁ hFIa hFIs₁

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]

private theorem levelBaseChangedTate_comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) :
    baseChangedTateMap p k (g.comp f) = (baseChangedTateMap p k g).comp (baseChangedTateMap p k f) := by
  change (tateMap p (g.comp f)).baseChange k = (tateMap p g).baseChange k ∘ₗ (tateMap p f).baseChange k
  rw [← LinearMap.baseChange_comp]
  rfl

/-- Composing the geometric maps indexed by `t` and `u` gives the map indexed
by `t * u`, for any compatible levels. -/
theorem oneDegeneracyTate_subst_comp (h₁ : N * t ∣ M) (h₂ : M * u ∣ P) :
    (oneDegeneracyTate M P u p k 1).comp (oneDegeneracyTate N M t p k 1) =
      oneDegeneracyTate N P (t * u) p k 1 := by
  unfold oneDegeneracyTate
  rw [← levelBaseChangedTate_comp, degLevelSubst_comp h₁ h₂]

omit [NeZero P] [NeZero u] [NeZero (t * u)] in
/-- The forgetful leg has divisor index `1`, independently of the level ratio. -/
theorem oneDegeneracyTate_incl_eq_subst_one (h : N * t ∣ M) :
    oneDegeneracyTate N M t p k 0 = oneDegeneracyTate N M 1 p k 1 :=
  congrArg (baseChangedTateMap p k) (degLevelIncl_eq_subst_one h)

#print axioms oneDegeneracyTate_subst_comp
#print axioms oneDegeneracyTate_incl_eq_subst_one

end
end Paper60.OggPort
