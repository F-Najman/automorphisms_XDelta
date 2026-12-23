import CheckEightSharper192
import SectionEightThreeCM

/-! # The conductor-12 improvement in the level-96 trace test -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five
open IndependentWork.GenusEnumeration Kernel SectionSeven

private def cap96 : Improvement := fun cs b => if cs = [1,3] then min b 4 else b

private theorem cap96_sound : Sound 96 [(2,5),(3,1)] cap96 := by
  intro χ he b hb
  unfold cap96
  split
  · next h => exact le_min hb (cm_96_of_type χ he h)
  · exact hb

theorem cm96A (hv : validB 96 0x802802802802802802802802 = true) :
    2 * Module.finrank ℂ (cmSubspaceDelta 96 (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta 96 (maskSub _ hv)) := by
  let l := passed true 96 [(2,5),(3,1)] 2 cap96
  have hc : certified true 96 [(2,5),(3,1)] 2 l.length cap96 = true := by decide +kernel
  have hm : (0x802802802802802802802802,16) ∈ l := by decide +kernel
  exact (passes_of_mem (by decide) (by decide) cap96_sound hc ⟨_,hm⟩).choose_spec.2.2

#print axioms cm96A

end Paper60.OggPort.Scan.Five
