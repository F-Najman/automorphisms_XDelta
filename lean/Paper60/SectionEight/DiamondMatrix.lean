import Paper60.ClaudeWork.DescentModular
import Paper60.NormalizerOrder
import NormalizerDelta.Gamma1Basic
import NormalizerDelta.StarCount
import NormalizerDelta.StarNorm
import NormalizerLean.AtkinLehner
import TauCeti.Geometry.Diffeomorphism.Group
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! # The projective matrix action on the compact analytic X₁(N) -/

namespace Paper60.SectionEight.DiamondMatrix

open Matrix Matrix.SpecialLinearGroup TauCeti
open Paper60.Analytic Paper60.ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

abbrev H (N : ℕ) [NeZero N] := gammaDelta N (pmOne N)
abbrev R (N : ℕ) [NeZero N] := NormalizerLean.GammaDeltaR N (pmOne N)
abbrev Norm (N : ℕ) [NeZero N] := Subgroup.normalizer (projectiveGroup (H N) : Set PSL(2, ℝ))
abbrev projSL := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem projective (Δ : Subgroup (ZMod N)ˣ) :
    (NormalizerLean.GammaDeltaR N Δ).map projSL = projectiveGroup (gammaDelta N Δ) := by
  rw [← gammaDeltaReal_eq_normalizerLean, gammaDeltaReal, Subgroup.map_map]
  rfl

def atkin {Q : ℕ} (hQ : Q ∣ N) {M : SL(2, ℝ)}
    (hM : NormalizerLean.IsAtkinLehner N Q M) : Norm N := by
  refine ⟨projSL M, ?_⟩
  unfold Norm H
  rw [← projective]
  apply Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ _)
  exact NormalizerLean.isAtkinLehner_mem_normG_pmGamma1R' hQ hM

def act : Norm N →* Aut (H N) where
  toFun := normalizerAut
  map_one' := by
    exact Subgroup.CompactifiedQuotient.conjBiholomorph_one
      (Subgroup.conjAct_pointwise_smul_eq_self (1 : Norm N).property)
  map_mul' a b := by
    exact (Subgroup.CompactifiedQuotient.conjBiholomorph_trans
      (Subgroup.conjAct_pointwise_smul_eq_self b.property)
      (Subgroup.conjAct_pointwise_smul_eq_self a.property)).symm

theorem modular_group (N : ℕ) [NeZero N] : ∃ M : Subgroup (Aut (gammaDelta N (pmOne N))),
    ∀ u, u ∈ M ↔ IsModular u := ⟨act.range, fun _ => Iff.rfl⟩

theorem act_eq_one_iff (g : Norm N) (M : SL(2, ℝ))
    (hg : (g : PSL(2, ℝ)) = projSL M) : act g = 1 ↔ M ∈ R N := by
  have hker : projSL.ker ≤ R N := by
    rw [QuotientGroup.ker_mk']
    intro x hx
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hx with rfl | rfl
    · exact Subgroup.one_mem _
    · rw [R, ← gammaDeltaReal_eq_normalizerLean]
      exact neg_one_mem_gammaDeltaReal N (pmOne N) (Subgroup.mem_zpowers _)
  rw [← map_one act]
  change normalizerAut g = normalizerAut (1 : Norm N) ↔ _
  rw [normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, hg, ← projective]
  change M ∈ ((R N).map projSL).comap projSL ↔ _
  rw [Subgroup.comap_map_eq_self hker]

theorem diamond_over {M : SL(2, ℝ)} (hD : NormalizerLean.IsAtkinLehner N 1 M) :
    ∀ x, forget (le_top : pmOne N ≤ ⊤) (act (atkin (one_dvd _) hD) x) =
      forget (le_top : pmOne N ≤ ⊤) x := by
    let d := atkin (one_dvd _) hD
    have hd : (d : PSL(2, ℝ)) ∈ projectiveGroup (gammaDelta N ⊤) := by
      rw [← projective]
      apply Subgroup.mem_map_of_mem
      rw [NormalizerLean.GammaDeltaR, NormalizerLean.GammaDelta_top']
      exact (NormalizerLean.isAtkinLehner_one_iff' N M).mp hD
    intro x
    have h := (le_top : pmOne N ≤ ⊤)
    have hE := Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hd)
    exact (Subgroup.compactifiedQuotientMap_compactifiedQuotientConj
      (Subgroup.conjAct_pointwise_smul_eq_self d.property) hE
      (projectiveGroup_mono h) (projectiveGroup_mono h) x).trans
      (congrFun (Subgroup.compactifiedQuotientConj_of_mem hd hE) _)

theorem fixed_of_trace_zero (g : Norm N) (M : SL(2, ℝ))
    (hg : (g : PSL(2, ℝ)) = projSL M) (ht : M 0 0 + M 1 1 = 0) :
    ∃ x : Curve (H N), act g x = x := by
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
    (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) : Curve (H N))
  rw [hg]
  exact congrArg (fun w : ℍ => (Subgroup.CompactifiedQuotient.ofQuotient
    (Quotient.mk'' w) : Curve (H N))) hz

end
end Paper60.SectionEight.DiamondMatrix
