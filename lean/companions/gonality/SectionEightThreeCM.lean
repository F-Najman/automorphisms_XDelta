import SectionEightMixedCM
import Paper60.FullScanWork.Genus69
import Paper60.SectionSeven.CM

/-! # CM estimates for the prime-three certificates

The uniform small-level test suffices at candidate levels where it passes.
At the other levels check the character bound on the individual mask.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three
open IndependentWork.GenusEnumeration Kernel
open FullScanSpec FullScanWork FullScanWork.Fac69 SectionSeven
open CMBridgeWork CongruenceSubgroup

variable {N m : ℕ} [NeZero N]

theorem uniform_cm (hv : validB N m = true) (h2 : 2 ≤ N) (hu : N ≤ 200)
    (hc : N ∈ candidates) (hs : N ∉ Small69.smallFails) :
    2 * Module.finrank ℂ (cmSubspaceDelta N (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta N (maskSub _ hv)) := by
  have hn : ¬ flagged N := fun h => hs ((Small69.small_iff N h2 hu).mp ⟨hc, h⟩)
  apply cm_inequality_gammaDelta_of_character_bounds N _ (neg_one_mem_maskSub hv)
  intro χ
  have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ _ χ.val).mp
    χ.property _ (neg_one_mem_maskSub hv)
  have hc' := EvenCharacterTypes.evenSelection_code N χ.val he
  have h := ScoreSound.result N h2 _ hc'
  have hlt : ¬ threshold12 N ≤ 24 * score N (EvenCharacterTypes.code N χ.val) :=
    fun h' => hn (.inr ⟨_, hc', h'⟩)
  have hb := CharacterHeckeWork.EpsLocalId.finrank_cm_le_paperScore Ribet.count N χ.val he
  have hg := Genus69.twelve_genus N
  omega

theorem individual_cm (hv : validB N m = true) (h1 : 13 ≤ N) (h2 : N ≤ 200)
    (fs : List (ℕ × ℕ)) (t s : ℕ)
    (h : certified true N fs t (passed true N fs t unchanged).length unchanged = true)
    (hm : (m, s) ∈ passed true N fs t unchanged) :
    2 * Module.finrank ℂ (cmSubspaceDelta N (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta N (maskSub _ hv)) := by
  obtain ⟨_, _, _, hc⟩ := passes_of_mem h1 h2 (sound_unchanged _) h ⟨(m,s), hm⟩
  exact hc

#print axioms uniform_cm
#print axioms individual_cm

end Paper60.OggPort.Scan.Three
