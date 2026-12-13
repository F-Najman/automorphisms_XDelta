import Paper60.NormalizerOrder
import NormalizerDelta.Gamma1Basic
import NormalizerDelta.StarNorm
import NormalizerLean.AtkinLehner
import TauCeti.Geometry.Diffeomorphism.Group
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! # Atkin–Lehner witnesses for the order-48 exclusion on X₁(24)

Write U for an Atkin–Lehner matrix at 3 and W for the Fricke matrix.
The square of U is the nontrivial diamond ±11, and U W U = W. Both W
and U W are elliptic, so their induced automorphisms fix points.
-/

namespace Paper60.SectionEight.Central48Matrices

open Matrix Matrix.SpecialLinearGroup TauCeti Paper60.Analytic
open NormalizerLean (pmOne)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

private abbrev H := gammaDelta 24 (pmOne 24)
private abbrev Norm := Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ))
private abbrev projSL := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

private theorem projective :
    (gammaDeltaReal 24 (pmOne 24)).map projSL = projectiveGroup H := by
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

private def atkin {Q : ℕ} (hQ : Q ∣ 24) {M : SL(2, ℝ)}
    (hM : NormalizerLean.IsAtkinLehner 24 Q M) : Norm := by
  refine ⟨projSL M, ?_⟩
  unfold Norm
  rw [← projective]
  apply Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ _)
  rw [gammaDeltaReal_eq_normalizerLean]
  exact NormalizerLean.isAtkinLehner_mem_normG_pmGamma1R' hQ hM

private def act : Norm →* Aut H where
  toFun := normalizerAut
  map_one' := by
    exact Subgroup.CompactifiedQuotient.conjBiholomorph_one
      (Subgroup.conjAct_pointwise_smul_eq_self (1 : Norm).property)
  map_mul' a b := by
    exact (Subgroup.CompactifiedQuotient.conjBiholomorph_trans
      (Subgroup.conjAct_pointwise_smul_eq_self b.property)
      (Subgroup.conjAct_pointwise_smul_eq_self a.property)).symm

private theorem fixed_of_trace_zero (g : Norm) (M : SL(2, ℝ))
    (hg : (g : PSL(2, ℝ)) = projSL M) (ht : M 0 0 + M 1 1 = 0) :
    ∃ x : Curve H, act g x = x := by
  let A : GL (Fin 2) ℝ := M
  have ha : 0 < A.val.det := by
    change 0 < (M : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [M.det_coe]
    norm_num
  have hell : A.IsElliptic := by
    change (M : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
    rw [Matrix.discr_fin_two, M.det_coe, trace_fin_two, ht]
    norm_num
  let z := UpperHalfPlane.fixedPt A hell
  have hz : M • z = z := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt ha hell).mpr rfl
  refine ⟨.ofQuotient (Quotient.mk'' z), ?_⟩
  change Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' ((g : PSL(2, ℝ)) • z)) =
    (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) : Curve H)
  rw [hg]
  exact congrArg (fun w : ℍ => (Subgroup.CompactifiedQuotient.ofQuotient
    (Quotient.mk'' w) : Curve H)) hz

private def U : SL(2, ℝ) :=
  ⟨(Real.sqrt 3)⁻¹ • !![3, 1; 24, 9], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def W : SL(2, ℝ) :=
  ⟨(Real.sqrt 24)⁻¹ • !![0, -1; 24, 0], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private theorem square_not_mem : U ^ 2 ∉ gammaDeltaReal 24 (pmOne 24) := by
  have hs : ((U ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![11, 4; 96, 35] := by
    rw [sq, coe_mul]
    refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
      (by norm_num) (W := !![3, 1; 24, 9]) (A := !![3, 1; 24, 9]) ?_
    rw [mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [gammaDeltaReal_eq_normalizerLean]
  intro hm
  obtain ⟨u, hu, he⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR
    (a := 11) (b := 4) (c := 96) (d := 35) (by norm_num; exact hs) hm
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl <;> exact absurd he (by decide)

private theorem fricke_relation : U * W * U = W := by
  apply Subtype.ext
  rw [coe_mul, coe_mul]
  refine NormalizerLean.smul_mul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
    (by norm_num) (W := !![3, 1; 24, 9]) (A := !![3, 1; 24, 9]) ?_
  rw [show (W : Matrix (Fin 2) (Fin 2) ℝ) = (Real.sqrt 24)⁻¹ • !![0, -1; 24, 0] from rfl,
    Matrix.mul_smul, Matrix.smul_mul, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem square_ne (g : Norm) (hg : (g : PSL(2, ℝ)) = projSL U) :
    act g ^ 2 ≠ 1 := by
  have hker : projSL.ker ≤ gammaDeltaReal 24 (pmOne 24) := by
    rw [QuotientGroup.ker_mk']
    intro x hx
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact neg_one_mem_gammaDeltaReal 24 (pmOne 24) (Subgroup.mem_zpowers _)
  intro h
  rw [← map_pow, ← map_one act] at h
  change normalizerAut (g ^ 2) = normalizerAut (1 : Norm) at h
  rw [normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.coe_pow, hg, ← map_pow, ← projective] at h
  exact square_not_mem ((Subgroup.comap_map_eq_self hker).le h)

/-- The two modular automorphisms needed in `Central48.exclude_of_fixed_counts`. -/
theorem witnesses : ∃ a b : Aut (gammaDelta 24 (pmOne 24)),
    IsModular a ∧ IsModular b ∧ a * b ≠ b * a ∧ a ^ 2 ≠ 1 ∧
    (∃ x, b x = x) ∧ ∃ x, (a * b) x = x := by
  have hU : NormalizerLean.IsAtkinLehner 24 3 U :=
    ⟨1, 1, 1, 3, by decide, by norm_num [U]⟩
  have hW : NormalizerLean.IsAtkinLehner 24 24 W :=
    ⟨0, -1, 1, 0, by decide, by norm_num [W]⟩
  let a := atkin (by decide : 3 ∣ 24) hU
  let b := atkin (by decide : 24 ∣ 24) hW
  have ha := square_ne a rfl
  refine ⟨act a, act b, normalizerAut_isModular a, normalizerAut_isModular b, ?_, ha,
    fixed_of_trace_zero b W rfl (by simp [W]), ?_⟩
  · have hrel : a * b * a = b := by
      apply Subtype.ext
      change projSL U * projSL W * projSL U = projSL W
      rw [← map_mul, ← map_mul, fricke_relation]
    intro hcomm
    have h := congrArg act hrel
    rw [map_mul, map_mul, hcomm, mul_assoc, ← sq] at h
    exact ha (mul_left_cancel (h.trans (mul_one _).symm))
  · rw [← map_mul]
    apply fixed_of_trace_zero _ (U * W)
    · exact (map_mul projSL U W).symm
    · rw [coe_mul, Matrix.mul_apply, Matrix.mul_apply]
      simp [U, W, Fin.sum_univ_two]
      ring

end

end Paper60.SectionEight.Central48Matrices
