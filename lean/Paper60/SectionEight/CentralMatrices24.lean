import Paper60.SectionEight.CentralCovers24
import Paper60.AutomorphismLiftingWork.L36Six

/-! # The modular group at level 24 is nonabelian

The commutator of an Atkin–Lehner element for 3 and the Fricke involution is
represented by (11,4;96,35), which acts by the nontrivial diamond ±11.
-/

namespace Paper60.SectionEight.CentralMatrices24

open Matrix Matrix.SpecialLinearGroup TauCeti
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries
open Paper60.ClaudeWork.CorollaryX1 X1Covers CentralCovers24
open NormalizerLean (pmOne)
open scoped MatrixGroups

noncomputable section

private abbrev Norm := Subgroup.normalizer (projectiveGroup (X1Group 24) : Set PSL(2, ℝ))

private def atkin {Q : ℕ} (hQ : Q ∣ 24) {W : SL(2, ℝ)}
    (hW : NormalizerLean.IsAtkinLehner 24 Q W) : Norm :=
  ⟨projSL W, proj_mem_normalizer 24 _ _ (by
    rw [gammaDeltaReal_eq_normalizerLean]
    exact NormalizerLean.isAtkinLehner_mem_normG_pmGamma1R' hQ hW)⟩

private def U : SL(2, ℝ) :=
  ⟨(Real.sqrt 3)⁻¹ • !![3, 1; 24, 9], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def W : SL(2, ℝ) :=
  ⟨(Real.sqrt 24)⁻¹ • !![0, -1; 24, 0], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def D : SL(2, ℝ) :=
  ⟨!![11, 4; 96, 35], by norm_num [det_fin_two]⟩

private theorem commutator : U * W = D * (W * U) := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, coe_mul]
  change ((Real.sqrt 3)⁻¹ • !![(3 : ℝ), 1; 24, 9]) *
      ((Real.sqrt 24)⁻¹ • !![(0 : ℝ), -1; 24, 0]) =
    !![(11 : ℝ), 4; 96, 35] * (((Real.sqrt 24)⁻¹ • !![(0 : ℝ), -1; 24, 0]) *
      ((Real.sqrt 3)⁻¹ • !![(3 : ℝ), 1; 24, 9]))
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, mul_fin_two, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem diamond_nontrivial : D ∉ gammaDeltaReal 24 (pmOne 24) := by
  rw [gammaDeltaReal_eq_normalizerLean]
  intro hm
  obtain ⟨u, hu, he⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR
    (a := 11) (b := 4) (c := 96) (d := 35) (by norm_num [D]) hm
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl <;> exact absurd he (by decide)

theorem noncommutative : ¬ IsMulCommutative M := by
  intro hc
  have hU : NormalizerLean.IsAtkinLehner 24 3 U :=
    ⟨1, 1, 1, 3, by decide, by norm_num [U]⟩
  have hW : NormalizerLean.IsAtkinLehner 24 24 W :=
    ⟨0, -1, 1, 0, by decide, by norm_num [W]⟩
  let a := atkin (by decide : 3 ∣ 24) hU
  let b := atkin (by decide : 24 ∣ 24) hW
  let c : Norm := a * b * (b * a)⁻¹
  have hcD : (c : PSL(2, ℝ)) = projSL D := by
    change projSL U * projSL W * (projSL W * projSL U)⁻¹ = projSL D
    rw [← map_mul, commutator, map_mul, map_mul, mul_inv_cancel_right]
  have hcomm : normalizerAut a * normalizerAut b = normalizerAut b * normalizerAut a :=
    congrArg (fun z : M => (z : X1Aut 24))
      (hc.is_comm.comm ⟨_, normalizerAut_isModular a⟩ ⟨_, normalizerAut_isModular b⟩)
  have he : normalizerAut c = normalizerAut (1 : Norm) := by
    have hcb : c * (b * a) = a * b := inv_mul_cancel_right _ _
    apply mul_right_cancel (b := normalizerAut (b * a))
    rw [← L36.normalizerAut_mul, hcb, L36.normalizerAut_one, one_mul,
      L36.normalizerAut_mul, L36.normalizerAut_mul, hcomm]
  rw [normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, hcD, ← map_gammaDeltaReal] at he
  apply diamond_nontrivial
  exact (comap_map_gammaDeltaReal 24 (pmOne 24) (Subgroup.mem_zpowers _)).le he

end

end Paper60.SectionEight.CentralMatrices24
