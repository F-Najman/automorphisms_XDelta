import Paper60.ClaudeWork.DescentModular
import Paper60.ClaudeWork.CorollaryX1Levels

/-!
# Descent of modular automorphisms; Corollary 1.2 (second sentence) and Remark 9.2

* `normalizerAut_descends`: if `g` normalizes the projective images of both `Γ_Δ(N)` and
  `Γ_Δ'(N)`, `Δ ≤ Δ'`, then the automorphism of `X_Δ(N)` induced by `g` lies over the
  automorphism of `X_Δ'(N)` induced by `g`.
* `projective_normalizer_pmOne_le_top`: the normalizer of `±Γ₁(N)` in `PSL₂(ℝ)` is contained in
  the normalizer of `Γ₀(N)` (Kim–Koo, Lang; `NormalizerLean.normG_pmGamma1R_le_Norm0`).
* `corollary_1_2_descends`: given the analytic classification, every automorphism of `X₁(N)`
  (`N ≥ 3`, `N ≠ 4`, genus at least two) lies over an automorphism of `X₀(N)`;
  unconditionally at `N = 13, 16, 18`.
* `remark_9_2`: given the analytic classification, an automorphism of `X_Δ(N)` lying over a
  non-modular automorphism of `X₀(N)` forces `(N, Δ)` to be exceptional; specializations at
  `63` and `108`.
-/

noncomputable section

open scoped MatrixGroups
open TauCeti

namespace Paper60.ClaudeWork.DescentCorollaries

open Paper60 Paper60.Analytic Paper60.ClaudeWork.DescentModular

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}

/-! ## 1. Descent of the automorphism induced by a common normalizing element -/

/-- **Modular automorphisms descend.** If `g` normalizes the projective images of `Γ_Δ(N)` and
of `Γ_Δ'(N)`, `Δ ≤ Δ'`, then the automorphism of `X_Δ(N)` induced by `g` lies over the
automorphism of `X_Δ'(N)` induced by `g`. -/
theorem normalizerAut_descends (h : Δ ≤ Δ')
    (g : Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)))
    (hg : (g : PSL(2, ℝ)) ∈
      Subgroup.normalizer (projectiveGroup (gammaDelta N Δ') : Set PSL(2, ℝ)))
    (x : Curve (gammaDelta N Δ)) :
    forget h (normalizerAut g x) = normalizerAut ⟨g, hg⟩ (forget h x) :=
  Subgroup.compactifiedQuotientMap_compactifiedQuotientConj _ _
    (projectiveGroup_mono h) (projectiveGroup_mono h) x

/-- The same, for a modular automorphism `u` of `X_Δ(N)` given with its normalizing element. -/
theorem modular_descends (h : Δ ≤ Δ') (u : Aut (gammaDelta N Δ))
    (g : Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)))
    (hgu : normalizerAut g = u)
    (hg : (g : PSL(2, ℝ)) ∈
      Subgroup.normalizer (projectiveGroup (gammaDelta N Δ') : Set PSL(2, ℝ))) :
    ∀ x, forget h (u x) = normalizerAut ⟨g, hg⟩ (forget h x) := by
  subst hgu
  exact normalizerAut_descends h g hg

/-- If the normalizer of the image of `Γ_Δ(N)` is contained in that of `Γ_Δ'(N)`, every modular
automorphism of `X_Δ(N)` lies over a modular automorphism of `X_Δ'(N)`. -/
theorem exists_modular_descent (h : Δ ≤ Δ')
    (hN : Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)) ≤
      Subgroup.normalizer (projectiveGroup (gammaDelta N Δ') : Set PSL(2, ℝ)))
    (u : Aut (gammaDelta N Δ)) (hu : IsModular u) :
    ∃ v : Aut (gammaDelta N Δ'), IsModular v ∧ ∀ x, forget h (u x) = v (forget h x) := by
  obtain ⟨g, hgu⟩ := hu
  exact ⟨_, normalizerAut_isModular _, modular_descends h u g hgu (hN g.2)⟩

/-! ## 2. The normalizer of `±Γ₁(N)` normalizes `Γ₀(N)` -/

/-- For `Δ = ⊤` the group `Γ_Δ(N)` is `Γ₀(N)`. -/
theorem gammaDelta_top' (M : ℕ) : gammaDelta M ⊤ = CongruenceSubgroup.Gamma0 M := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- The projection `SL₂(ℝ) → PSL₂(ℝ)`. -/
abbrev projSL := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem map_gammaDeltaReal (M : ℕ) (Θ : Subgroup (ZMod M)ˣ) :
    (gammaDeltaReal M Θ).map projSL = projectiveGroup (gammaDelta M Θ) := by
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_map_gammaDeltaReal (M : ℕ) (Θ : Subgroup (ZMod M)ˣ) (hΘ : (-1 : (ZMod M)ˣ) ∈ Θ) :
    ((gammaDeltaReal M Θ).map projSL).comap projSL = gammaDeltaReal M Θ := by
  apply Subgroup.comap_map_eq_self
  rw [QuotientGroup.ker_mk']
  intro g hg
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact (gammaDeltaReal M Θ).one_mem
  · exact neg_one_mem_gammaDeltaReal M Θ hΘ

/-- A real lift of a projective normalizing element normalizes the real group. -/
theorem mem_normalizer_of_proj_mem (M : ℕ) (Θ : Subgroup (ZMod M)ˣ) (hΘ : (-1 : (ZMod M)ˣ) ∈ Θ)
    (s : SL(2, ℝ))
    (hs : projSL s ∈ Subgroup.normalizer (projectiveGroup (gammaDelta M Θ) : Set PSL(2, ℝ))) :
    s ∈ Subgroup.normalizer (gammaDeltaReal M Θ : Set SL(2, ℝ)) := by
  rw [← map_gammaDeltaReal] at hs
  have hs' : s ∈ (Subgroup.normalizer
      ((gammaDeltaReal M Θ).map projSL : Set PSL(2, ℝ))).comap projSL := hs
  rwa [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_map_gammaDeltaReal M Θ hΘ] at hs'

/-- The projection of a real normalizing element normalizes the projective group. -/
theorem proj_mem_normalizer (M : ℕ) (Θ : Subgroup (ZMod M)ˣ) (s : SL(2, ℝ))
    (hs : s ∈ Subgroup.normalizer (gammaDeltaReal M Θ : Set SL(2, ℝ))) :
    projSL s ∈ Subgroup.normalizer (projectiveGroup (gammaDelta M Θ) : Set PSL(2, ℝ)) := by
  rw [← map_gammaDeltaReal]
  exact Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ hs)

/-- **Kim–Koo, Lang.** The normalizer of `±Γ₁(N)` in `PSL₂(ℝ)` is contained in the normalizer of
`Γ₀(N)` (for every `N ≥ 1`; at `N = 4` the two groups `±Γ₁(4)` and `Γ₀(4)` coincide). -/
theorem projective_normalizer_pmOne_le_top (N : ℕ) [NeZero N] :
    Subgroup.normalizer
        (projectiveGroup (gammaDelta N (NormalizerLean.pmOne N)) : Set PSL(2, ℝ)) ≤
      Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)) := by
  intro g hg
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) g
  have hs := mem_normalizer_of_proj_mem N _ (Subgroup.mem_zpowers _) s hg
  rw [gammaDeltaReal_eq_normalizerLean] at hs
  have h0 : s ∈ NormalizerLean.Norm0 N := NormalizerLean.normG_pmGamma1R_le_Norm0 N hs
  apply proj_mem_normalizer
  have hR : gammaDeltaReal N ⊤ = NormalizerLean.Gamma0R N := by
    rw [gammaDeltaReal, gammaDelta_top']
    rfl
  rwa [hR]

/-! ## 3. Corollary 1.2, second sentence -/

/-- **Corollary 1.2, second sentence** (conditional on the analytic classification): every
automorphism of `X₁(N)` lies over an automorphism of `X₀(N)` under the natural map. -/
theorem corollary_1_2_descends (classification : Paper60.AnalyticClassification) (N : ℕ)
    [NeZero N] (h3 : 3 ≤ N) (h4 : N ≠ 4)
    (hg : 2 ≤ Analytic.genus (gammaDelta N (NormalizerLean.pmOne N)))
    (u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N))) :
    ∃ v : Analytic.Aut (gammaDelta N ⊤),
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) := by
  obtain ⟨v, -, hv⟩ := exists_modular_descent le_top (projective_normalizer_pmOne_le_top N) u
    ((CorollaryX1.corollary_1_2 classification N h3 h4 hg).1 u)
  exact ⟨v, hv⟩

/-- The descent with the extra information that `v` is modular. -/
theorem corollary_1_2_descends_modular (classification : Paper60.AnalyticClassification)
    (N : ℕ) [NeZero N] (h3 : 3 ≤ N) (h4 : N ≠ 4)
    (hg : 2 ≤ Analytic.genus (gammaDelta N (NormalizerLean.pmOne N)))
    (u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N))) :
    ∃ v : Analytic.Aut (gammaDelta N ⊤), IsModular v ∧
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) :=
  exists_modular_descent le_top (projective_normalizer_pmOne_le_top N) u
    ((CorollaryX1.corollary_1_2 classification N h3 h4 hg).1 u)

/-- Corollary 1.2, second sentence, unconditionally at level 13. -/
theorem corollary_1_2_descends_at_13 (u : Analytic.Aut (gammaDelta 13 (NormalizerLean.pmOne 13))) :
    ∃ v : Analytic.Aut (gammaDelta 13 ⊤),
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) := by
  obtain ⟨v, -, hv⟩ := exists_modular_descent le_top (projective_normalizer_pmOne_le_top 13) u
    (CorollaryX1.corollary_1_2_at_13'.1 u)
  exact ⟨v, hv⟩

/-- Corollary 1.2, second sentence, unconditionally at level 16. -/
theorem corollary_1_2_descends_at_16 (u : Analytic.Aut (gammaDelta 16 (NormalizerLean.pmOne 16))) :
    ∃ v : Analytic.Aut (gammaDelta 16 ⊤),
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) := by
  obtain ⟨v, -, hv⟩ := exists_modular_descent le_top (projective_normalizer_pmOne_le_top 16) u
    (CorollaryX1.corollary_1_2_at_16'.1 u)
  exact ⟨v, hv⟩

/-- Corollary 1.2, second sentence, unconditionally at level 18. -/
theorem corollary_1_2_descends_at_18 (u : Analytic.Aut (gammaDelta 18 (NormalizerLean.pmOne 18))) :
    ∃ v : Analytic.Aut (gammaDelta 18 ⊤),
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) := by
  obtain ⟨v, -, hv⟩ := exists_modular_descent le_top (projective_normalizer_pmOne_le_top 18) u
    (CorollaryX1.corollary_1_2_at_18'.1 u)
  exact ⟨v, hv⟩

/-! ## 4. Remark 9.2 -/

/-- **Remark 9.2** (conditional on the analytic classification): if an automorphism `u` of
`X_Δ(N)` lies over a non-modular automorphism `v` of `X₀(N)`, then `(N, Δ)` is exceptional. -/
theorem remark_9_2 (classification : Paper60.AnalyticClassification) (N : ℕ) [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (v : Analytic.Aut (gammaDelta N ⊤)) (hv : ¬ Analytic.IsModular v)
    (u : Analytic.Aut (gammaDelta N Δ))
    (hu : ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x)) :
    IsExceptionalLevel N Δ :=
  (classification N Δ hΔ hg).mp
    ⟨u, fun hmod => hv ((isModular_iff_of_descends hΔ le_top u v hu).mp hmod)⟩

theorem isExceptionalLevel_63_iff' (Δ : Subgroup (ZMod 63)ˣ) :
    IsExceptionalLevel 63 Δ ↔ Δ = ⊤ ∨ Δ = delta63 := by
  rw [isExceptionalLevel_iff]
  simp

theorem isExceptionalLevel_108_iff' (Δ : Subgroup (ZMod 108)ˣ) :
    IsExceptionalLevel 108 Δ ↔ Δ = ⊤ := by
  rw [isExceptionalLevel_iff]
  simp

/-- **Remark 9.2 at level 63** (conditional on the analytic classification): a non-modular
automorphism of `X₀(63)` lifts to `X_Δ(63)` only for `Δ = (ℤ/63)ˣ` or `Δ = Δ₆₃`. -/
theorem remark_9_2_at_63 (classification : Paper60.AnalyticClassification)
    (Δ : Subgroup (ZMod 63)ˣ) (hΔ : (-1 : (ZMod 63)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 63 Δ))
    (v : Analytic.Aut (gammaDelta 63 ⊤)) (hv : ¬ Analytic.IsModular v)
    (u : Analytic.Aut (gammaDelta 63 Δ))
    (hu : ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x)) :
    Δ = ⊤ ∨ Δ = delta63 :=
  (isExceptionalLevel_63_iff' Δ).mp (remark_9_2 classification 63 Δ hΔ hg v hv u hu)

/-- **Remark 9.2 at level 108** (conditional on the analytic classification): a non-modular
automorphism of `X₀(108)` lifts to no `X_Δ(108)` with `Δ ≠ (ℤ/108)ˣ`. -/
theorem remark_9_2_at_108 (classification : Paper60.AnalyticClassification)
    (Δ : Subgroup (ZMod 108)ˣ) (hΔ : (-1 : (ZMod 108)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 108 Δ))
    (v : Analytic.Aut (gammaDelta 108 ⊤)) (hv : ¬ Analytic.IsModular v)
    (u : Analytic.Aut (gammaDelta 108 Δ))
    (hu : ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x)) :
    Δ = ⊤ :=
  (isExceptionalLevel_108_iff' Δ).mp (remark_9_2 classification 108 Δ hΔ hg v hv u hu)

end Paper60.ClaudeWork.DescentCorollaries

/-! ## Axiom checks -/
