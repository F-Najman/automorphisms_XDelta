import CheckEightScan
import CheckScanCriterion
import CheckScanPerDelta

/-! # CM estimates for the mixed product trace tests at 2 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed
open IndependentWork.GenusEnumeration Kernel
open FullScanSpec FullScanWork FullScanWork.Fac69 SectionSeven
open AlgebraicCurve ModularCurve
open scoped Classical

variable {N m : ℕ} [NeZero N]

/-- At level 35 the uniform score is zero for every even character.
This avoids any reliance on the table for the flagged small levels. -/
theorem cm35 (Δ : Subgroup (ZMod 35)ˣ) (hs : (-1 : (ZMod 35)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 35 Δ)) :
    2 * Module.finrank ℂ (cmSubspaceDelta 35 Δ) + 1 < Analytic.genus (gammaDelta 35 Δ) := by
  have hf : FacOK 35 [(5,1),(7,1)] := facB_sound (by decide +kernel)
  have hc : 35 ∈ candidates := Small69.cand_small hf (by decide) (by decide +kernel)
  have hn : ¬ flagged 35 := fun h =>
    (by decide +kernel : 35 ∉ Small69.smallFails)
      ((Small69.small_iff 35 (by decide) (by decide)).mp ⟨hc, h⟩)
  have ht : threshold12 35 = 24 := by rw [Check69.thr_eq hf]; decide +kernel
  apply cm_of_perDelta Δ hs
  rw [perDelta, excess_eq]
  have hb : ∑ χ : deltaCharacters Δ, paperScore 35 (CMBridgeWork.EvenCharacterTypes.code 35 χ.val) ≤ 0 := by
    refine Finset.sum_nonpos fun χ _ => ?_
    have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
    have hc' := CMBridgeWork.EvenCharacterTypes.evenSelection_code 35 χ.val (he _ hs)
    have h := ScoreSound.result 35 (by decide) _ hc'
    have hlt : ¬ threshold12 35 ≤ 24 * score 35 (CMBridgeWork.EvenCharacterTypes.code 35 χ.val) :=
      fun h' => hn (.inr ⟨_, hc', h'⟩)
    omega
  omega

/-- At flagged levels use the individual mask with the certified trivial
character bound zero and the unmodified local score. -/
theorem cm_checked (hv : validB N m = true) (h1 : 13 ≤ N) (h2 : N ≤ 200)
    (fs : List (ℕ × ℕ)) (s : ℕ)
    (h : certified true N fs 0 (passed true N fs 0 unchanged).length unchanged = true)
    (hm : (m, s) ∈ passed true N fs 0 unchanged) :
    2 * Module.finrank ℂ (cmSubspaceDelta N (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta N (maskSub _ hv)) := by
  obtain ⟨_, _, _, hc⟩ := passes_of_mem h1 h2 (sound_unchanged _) h ⟨(m,s), hm⟩
  exact hc

theorem modular_of_trace (hv : validB N m = true) (hp : ¬ 2 ∣ N)
    (hg : 2 ≤ Analytic.genus (gammaDelta N (maskSub _ hv)))
    (hc : 2 * Module.finrank ℂ (cmSubspaceDelta N (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta N (maskSub _ hv)))
    (ht : ((2 : ℝ) + 1)^2 < fullTrace (maskSub _ hv) 2 hp) :
    (∀ u : Analytic.Aut (gammaDelta N (maskSub _ hv)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar N (maskSub _ hv) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar N (maskSub _ hv)), IsFourierModular N (maskSub _ hv) ι a := by
  rw [trace_comparison] at ht
  have hn := neg_one_mem_maskSub hv
  exact ⟨modularityCriterion_analytic _ 2 hp hn hg (.inl ⟨hc, ht⟩),
    fun ι => modularityCriterion _ 2 hp ι hn (.inl ⟨hc, ht⟩)⟩

#print axioms cm35
#print axioms cm_checked
#print axioms modular_of_trace

end Paper60.OggPort.Scan.Mixed
