import Paper60.ClaudeWork.DescentModular
import Paper60.NormalizerOrder
import NormalizerDelta.Gamma1Basic
import NormalizerDelta.StarCount
import NormalizerDelta.StarNorm
import NormalizerLean.AtkinLehner
import TauCeti.Geometry.Diffeomorphism.Group
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! # A fixed-point involution centralizing a nontrivial diamond on X₁(22)

The trace-zero representative W of the Atkin–Lehner class at 2 has square
−I. For the representative D of the diamond 3, the matrix (DW)⁻¹WD has
lower row (176, −21), congruent to (0, 1) modulo 22.
-/

namespace Paper60.SectionEight.DiamondInvolution

open Matrix Matrix.SpecialLinearGroup TauCeti
open Paper60.Analytic Paper60.ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

private abbrev H := gammaDelta 22 (pmOne 22)
private abbrev R := NormalizerLean.GammaDeltaR 22 (pmOne 22)
private abbrev Norm := Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ))
private abbrev projSL := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

private theorem projective (Δ : Subgroup (ZMod 22)ˣ) :
    (NormalizerLean.GammaDeltaR 22 Δ).map projSL = projectiveGroup (gammaDelta 22 Δ) := by
  rw [← gammaDeltaReal_eq_normalizerLean, gammaDeltaReal, Subgroup.map_map]
  rfl

private def atkin {Q : ℕ} (hQ : Q ∣ 22) {M : SL(2, ℝ)}
    (hM : NormalizerLean.IsAtkinLehner 22 Q M) : Norm := by
  refine ⟨projSL M, ?_⟩
  unfold Norm H
  rw [← projective]
  apply Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ _)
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

theorem modular_group : ∃ M : Subgroup (Aut (gammaDelta 22 (pmOne 22))),
    ∀ u, u ∈ M ↔ IsModular u := ⟨act.range, fun _ => Iff.rfl⟩

private theorem act_eq_one_iff (g : Norm) (M : SL(2, ℝ))
    (hg : (g : PSL(2, ℝ)) = projSL M) : act g = 1 ↔ M ∈ R := by
  have hker : projSL.ker ≤ R := by
    rw [QuotientGroup.ker_mk']
    intro x hx
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hx with rfl | rfl
    · exact Subgroup.one_mem _
    · rw [R, ← gammaDeltaReal_eq_normalizerLean]
      exact neg_one_mem_gammaDeltaReal 22 (pmOne 22) (Subgroup.mem_zpowers _)
  rw [← map_one act]
  change normalizerAut g = normalizerAut (1 : Norm) ↔ _
  rw [normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, hg, ← projective]
  change M ∈ (R.map projSL).comap projSL ↔ _
  rw [Subgroup.comap_map_eq_self hker]

private def W : SL(2, ℝ) :=
  ⟨(Real.sqrt 2)⁻¹ • !![8, -3; 22, -8], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def D : SL(2, ℝ) := ⟨!![-7, 1; -22, 3], by norm_num [det_fin_two_of]⟩

private theorem hW : NormalizerLean.IsAtkinLehner 22 2 W :=
  ⟨4, -3, 1, -4, by decide, by norm_num [W]⟩

private theorem hD : NormalizerLean.IsAtkinLehner 22 1 D :=
  ⟨-7, 1, -1, 3, by decide, by norm_num [D]⟩

private theorem W_not_mem : W ∉ R := by
  intro hm
  have h := (NormalizerLean.isAtkinLehner_one_iff' 22 W).mpr
    (NormalizerLean.GammaDeltaR_le_Gamma0R hm)
  exact absurd (NormalizerLean.isAtkinLehner_unique (by decide : 2 ∣ 22) (one_dvd _) hW h)
    (by decide)

private theorem D_not_mem : D ∉ R := by
  intro hm
  obtain ⟨u, hu, he⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR
    (a := -7) (b := 1) (c := -22) (d := 3) (by norm_num [D]) hm
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl <;> exact absurd he (by decide)

private theorem W_sq : W ^ 2 = -1 := by
  apply Subtype.ext
  rw [sq, coe_mul, coe_neg, coe_one]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num) (W := !![8, -3; 22, -8]) (A := !![8, -3; 22, -8]) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem commutator_mem : (D * W)⁻¹ * (W * D) ∈ R := by
  let C : SL(2, ℝ) := ⟨!![67, -8; 176, -21], by norm_num [det_fin_two_of]⟩
  have he : (D * W)⁻¹ * (W * D) = C := by
    rw [inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    rw [coe_mul, coe_mul, coe_mul]
    change ((Real.sqrt 2)⁻¹ • !![8, -3; 22, -8]) * !![-7, 1; -22, 3] =
      !![-7, 1; -22, 3] * ((Real.sqrt 2)⁻¹ • !![8, -3; 22, -8]) * !![67, -8; 176, -21]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_fin_two, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [he]
  exact NormalizerLean.mem_GammaDeltaR_of_entries
    (a := 67) (b := -8) (c := 8) (d := -21) (u := 1)
    (by decide) (by norm_num [C]) (Subgroup.one_mem _) (by decide)

private theorem fixed (g : Norm) (hg : (g : PSL(2, ℝ)) = projSL W) :
    ∃ x : Curve H, act g x = x := by
  let A : GL (Fin 2) ℝ := W
  have ha : 0 < A.val.det := by
    change 0 < (W : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [W.det_coe]
    norm_num
  have hell : A.IsElliptic := by
    change (W : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
    rw [Matrix.discr_fin_two, W.det_coe, trace_fin_two]
    norm_num [W]
  let z := UpperHalfPlane.fixedPt A hell
  have hz : W • z = z := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt ha hell).mpr rfl
  refine ⟨.ofQuotient (Quotient.mk'' z), ?_⟩
  change Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' ((g : PSL(2, ℝ)) • z)) =
    (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) : Curve H)
  rw [hg]
  exact congrArg (fun w : ℍ => (Subgroup.CompactifiedQuotient.ofQuotient
    (Quotient.mk'' w) : Curve H)) hz

set_option maxHeartbeats 1500000 in
/-- A modular involution with a fixed point commutes with a nonidentity
deck transformation of X₁(22) → X₀(22). -/
theorem witnesses : ∃ w d : Aut (gammaDelta 22 (pmOne 22)),
    IsModular w ∧ orderOf w = 2 ∧ (∃ x, w x = x) ∧ d ≠ 1 ∧
    (∀ x, forget (le_top : pmOne 22 ≤ ⊤) (d x) = forget (le_top : pmOne 22 ≤ ⊤) x) ∧
    Commute w d := by
  let w := atkin (by decide : 2 ∣ 22) hW
  let d := atkin (one_dvd _) hD
  refine ⟨act w, act d, normalizerAut_isModular w, ?_, fixed w rfl,
    mt (act_eq_one_iff d D rfl).mp D_not_mem, ?_, ?_⟩
  · have hs : act w ^ 2 = 1 := by
      rw [← map_pow]
      apply (act_eq_one_iff _ (W ^ 2) (map_pow projSL W 2).symm).mpr
      rw [W_sq, R, ← gammaDeltaReal_eq_normalizerLean]
      exact neg_one_mem_gammaDeltaReal 22 (pmOne 22) (Subgroup.mem_zpowers _)
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hs) with h | h
    · exact (W_not_mem ((act_eq_one_iff w W rfl).mp (orderOf_eq_one_iff.mp h))).elim
    · exact h
  · have hd : (d : PSL(2, ℝ)) ∈ projectiveGroup (gammaDelta 22 ⊤) := by
      rw [← projective]
      apply Subgroup.mem_map_of_mem
      rw [NormalizerLean.GammaDeltaR, NormalizerLean.GammaDelta_top']
      exact (NormalizerLean.isAtkinLehner_one_iff' 22 D).mp hD
    intro x
    have h := (le_top : pmOne 22 ≤ ⊤)
    have hE := Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hd)
    exact (Subgroup.compactifiedQuotientMap_compactifiedQuotientConj
      (Subgroup.conjAct_pointwise_smul_eq_self d.property) hE
      (projectiveGroup_mono h) (projectiveGroup_mono h) x).trans
      (congrFun (Subgroup.compactifiedQuotientConj_of_mem hd hE) _)
  · change act w * act d = act d * act w
    symm
    rw [← map_mul, ← map_mul, ← inv_mul_eq_one]
    rw [← map_inv, ← map_mul]
    apply (act_eq_one_iff _ ((D * W)⁻¹ * (W * D)) ?_).mpr commutator_mem
    simp only [map_mul, map_inv]
    rfl

end

end Paper60.SectionEight.DiamondInvolution
