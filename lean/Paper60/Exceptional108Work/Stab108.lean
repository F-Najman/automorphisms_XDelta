import Paper60.Exceptional108Work.Lower108
import NormalizerLean.AtkinLehner

/-! # An order-six modular automorphism of `X₀(108)` fixing the cusp `∞`

`τ ↦ τ + 1/6` normalizes `Γ₀(108)` (`h(108) = 6`), fixes the cusp `∞`, and induces an
automorphism of exact order six of the compact curve. -/

namespace Paper60.Exceptional108

open TauCeti Matrix Matrix.SpecialLinearGroup NormalizerLean
open scoped MatrixGroups

noncomputable section

theorem hPart_108 : hPart 108 = 6 := by
  have h := hPart_isGreatest' 108
  have h6 : 6 ≤ hPart 108 := h.2 ⟨by norm_num, by norm_num⟩
  have h24 : hPart 108 ∣ 24 := h.1.1
  have hsq : hPart 108 ^ 2 ∣ 108 := h.1.2
  have hle : hPart 108 ≤ 24 := Nat.le_of_dvd (by norm_num) h24
  interval_cases hPart 108
  all_goals first | rfl | (exfalso; revert hsq; norm_num)

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal 108 ⊤

theorem k0_eq : K0 = Gamma0R 108 := by
  change gammaDeltaReal 108 ⊤ = _
  rw [gammaDeltaReal_eq_normalizerLean]
  unfold GammaDeltaR toR Gamma0R
  rw [← gammaDelta_eq_normalizerLean, gammaDelta108_top]

abbrev piZ : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem ker_piZ_le : piZ.ker ≤ K0 := by
  rw [QuotientGroup.ker_mk']
  intro g hg
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact K0.one_mem
  · exact neg_one_mem_gammaDeltaReal 108 ⊤ (Subgroup.mem_top _)

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup (gammaDelta 108 ⊤) := by
  change (gammaDeltaReal 108 ⊤).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

theorem S6_mem_normalizer : S 6 ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
  rw [k0_eq]
  exact S_mem_normalizer' (N := 108) (by rw [hPart_108])

theorem piS6_mem : piZ (S 6) ∈
    Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 108 ⊤) : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change S 6 ∈ (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact S6_mem_normalizer

abbrev gN : Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 108 ⊤) : Set PSL(2, ℝ)) :=
  ⟨piZ (S 6), piS6_mem⟩

/-- The modular automorphism `τ ↦ τ + 1/6`. -/
def tAut : Aut108 := Analytic.normalizerAut gN

theorem normalizerAut_mul
    (a b : Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 108 ⊤) : Set PSL(2, ℝ))) :
    Analytic.normalizerAut (a * b) = Analytic.normalizerAut a * Analytic.normalizerAut b := by
  apply Diffeomorph.ext
  intro x
  change _ = Analytic.normalizerAut a (Analytic.normalizerAut b x)
  have h := Subgroup.CompactifiedQuotient.conjBiholomorph_trans
    (Subgroup.conjAct_pointwise_smul_eq_self b.property)
    (Subgroup.conjAct_pointwise_smul_eq_self a.property)
  exact (congrArg (fun f : Aut108 => f x) h).symm

theorem normalizerAut_one :
    Analytic.normalizerAut
      (1 : Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 108 ⊤) : Set PSL(2, ℝ))) =
      1 := by
  apply Diffeomorph.ext
  intro x
  have h := Subgroup.CompactifiedQuotient.conjBiholomorph_one
    (Subgroup.conjAct_pointwise_smul_eq_self
      (1 : Subgroup.normalizer
        (Analytic.projectiveGroup (gammaDelta 108 ⊤) : Set PSL(2, ℝ))).property)
  exact congrArg (fun f : Aut108 => f x) h

theorem normalizerAut_pow
    (a : Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 108 ⊤) : Set PSL(2, ℝ)))
    (k : ℕ) : Analytic.normalizerAut (a ^ k) = Analytic.normalizerAut a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact normalizerAut_one
  | succ k ih => rw [pow_succ, normalizerAut_mul, ih, pow_succ]

theorem tAut_pow_eq_one_iff (k : ℕ) : tAut ^ k = 1 ↔ S 6 ^ k ∈ Gamma0R 108 := by
  rw [tAut, ← normalizerAut_pow, ← normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← k0_eq, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow]

theorem tAut_pow_six : tAut ^ 6 = 1 := by
  rw [tAut_pow_eq_one_iff]
  refine mem_Gamma0R_of_entries 1 1 0 1 ?_ (dvd_zero _)
  rw [coe_S_pow]
  norm_num

theorem S6_pow_not_mem {k : ℕ} (hk : ¬ (6 : ℤ) ∣ k) : S 6 ^ k ∉ Gamma0R 108 := by
  intro h
  obtain ⟨M, -, hM⟩ := mem_Gamma0R_iff.mp h
  have h01 := congrFun (congrFun hM 0) 1
  rw [coe_S_pow] at h01
  simp only [castM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.map_apply] at h01
  apply hk
  refine ⟨M 0 1, ?_⟩
  have : ((k : ℤ) : ℝ) = ((6 * M 0 1 : ℤ) : ℝ) := by
    push_cast
    rw [← h01]
    field_simp
    norm_num
  exact_mod_cast this

theorem tAut_pow_two_ne : tAut ^ 2 ≠ 1 := by
  rw [Ne, tAut_pow_eq_one_iff]
  exact S6_pow_not_mem (by decide)

theorem tAut_pow_three_ne : tAut ^ 3 ≠ 1 := by
  rw [Ne, tAut_pow_eq_one_iff]
  exact S6_pow_not_mem (by decide)

theorem tAut_infinityPoint : tAut infinityPoint = infinityPoint := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp ((gammaDelta 108 ⊤).cuspOrbitOfSL2Z 1)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold infinityPoint Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change (gN : PSL(2, ℝ)) • (sl2zToPSL2R 1 • (OnePoint.infty : OnePoint ℝ)) =
    sl2zToPSL2R 1 • OnePoint.infty
  simp only [map_one, one_smul]
  exact (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff (S 6)).mpr rfl

end
end Paper60.Exceptional108
