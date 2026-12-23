import SectionScanModularity
import CheckScanTrivial
import CheckScanTrivialLevels
import CheckScanTrivialExtra
import CheckScanTrivial216
import CheckScanAllInert
import CheckScanMixed
import CheckScanPerDelta

/-! # The ordinary quotient at the exceptional levels in Proposition 6.9

Fifty-six levels admit a sufficiently small CM dimension for the trivial
character. The two remaining levels use a different test in Proposition 4.1.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace Paper60.OggPort.Scan
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open ModularCurve Paper60.GonalityBridge Paper60.Levels Paper60.SectionSeven
open Paper60.CMBridgeWork.DimensionBridge CongruenceSubgroup TauCeti
open TauCeti.RiemannSurface

noncomputable section

def ordinaryCMLevels : List ℕ :=
  [207, 213, 216, 225, 240, 243, 252, 279, 285, 288, 300, 320, 324, 336, 351,
    360, 363, 375, 378, 384, 392, 400, 429, 432, 441, 480, 486, 504, 540,
    567, 576, 600, 640, 648, 675, 720, 756, 768, 784, 800, 864, 900, 972,
    1024, 1080, 1152, 1296, 1440, 1536, 1728, 2304, 2592, 3072, 3456, 4608, 6912]

variable {N : ℕ} [NeZero N]
local notation "H₀" => (⊤ : Subgroup (ZMod N)ˣ)

omit [NeZero N] in
theorem ordinary_cases (hm : N ∈ exactLevels) :
    N ∈ ordinaryCMLevels ∨ N = 256 ∨ N = 512 := by
  have hall : exactLevels.all
      (fun n => decide (n ∈ ordinaryCMLevels ∨ n = 256 ∨ n = 512)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)

theorem ordinary_cm_bound (hm : N ∈ ordinaryCMLevels) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) := by
  simp only [ordinaryCMLevels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cm_trivial_207
  · exact cm_inequality_gamma0_of_squarefree 213 (by decide) (by decide +kernel)
  · exact cm_trivial_216
  · exact cm_trivial_225
  · exact cm_trivial_240
  · exact cm_trivial_243
  · exact cm_trivial_252
  · exact cm_trivial_279
  · exact cm_inequality_gamma0_of_squarefree 285 (by decide) (by decide +kernel)
  · exact cm_trivial_288
  · exact cm_trivial_300
  · exact cm_trivial_320
  · exact cm_trivial_324
  · exact cm_trivial_336
  · exact cm_trivial_351
  · exact cm_trivial_360
  · exact cm_trivial_363
  · exact cm_trivial_375
  · exact cm_trivial_378
  · exact cm_trivial_384
  · exact cm_trivial_392
  · exact cm_trivial_400
  · exact cm_inequality_gamma0_of_squarefree 429 (by decide) (by decide +kernel)
  · exact cm_trivial_432
  · exact cm_trivial_441
  · exact cm_trivial_480
  · exact cm_trivial_486
  · exact cm_trivial_504
  · exact cm_trivial_540
  · exact cm_trivial_567
  · exact cm_trivial_576
  · exact cm_trivial_600
  · exact cm_trivial_640
  · exact cm_trivial_648
  · exact cm_trivial_675
  · exact cm_trivial_720
  · exact cm_trivial_756
  · exact cm_trivial_768
  · exact cm_trivial_784
  · exact cm_trivial_800
  · exact cm_trivial_864
  · exact cm_trivial_900
  · exact cm_trivial_972
  · exact cm_trivial_1024
  · exact cm_trivial_1080
  · exact cm_trivial_1152
  · exact cm_trivial_1296
  · exact cm_trivial_1440
  · exact cm_trivial_1536
  · exact cm_trivial_1728
  · exact cm_trivial_2304
  · exact cm_trivial_2592
  · exact cm_trivial_3072
  · exact cm_trivial_3456
  · exact cm_trivial_4608
  · exact cm_trivial_6912

theorem genus_top :
    Analytic.genus (gammaDelta N H₀) = Analytic.genus (Gamma0 N) := by
  congr 1
  exact gammaDelta_top_eq N

theorem ordinary_cm_both (hn : 200 < N) (hm : N ∈ ordinaryCMLevels) : both N H₀ := by
  refine both_of_cm_and_either H₀ (Subgroup.mem_top _) ?_
    (sectionSeven_complete H₀ (Subgroup.mem_top _) hn)
  rw [finrank_cmSubspaceDelta_top, genus_top]
  exact ordinary_cm_bound hm

/-- The actual CM inequality and one of the trace and gonality alternatives
at every level in Proposition 7.1(c). The numerical scan has 113 levels. -/
theorem proposition71c (hm : N ∈ scanX0Levels) :
    (2 * Module.finrank ℂ (cmSubspaceDelta N H₀) + 1 < Analytic.genus (gammaDelta N H₀)) ∧
    Paper60.SectionEight.passesEither N H₀ := by
  obtain ⟨hl, he, _⟩ := (mem_scanX0Levels_iff N).mp hm
  have hn : 200 < N := by omega
  refine ⟨?_, sectionSeven_complete H₀ (Subgroup.mem_top _) hn⟩
  by_cases hx : N ∈ exactLevels
  · rcases ordinary_cases hx with h | rfl | rfl
    · rw [finrank_cmSubspaceDelta_top, genus_top]
      exact ordinary_cm_bound h
    · omega
    · exact (he (by decide +kernel)).elim
  · exact Ribet.sectionSeven N hn hx H₀ (Subgroup.mem_top _)

theorem above200_of_perDelta (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (h : perDelta Δ) : both N Δ :=
  both_of_cm_and_either Δ hs (cm_of_perDelta Δ hs h) (sectionSeven_complete Δ hs hn)

/-- A direct use of part (b), independent of the dimension count at 216. -/
theorem ordinary_216_inert : both 216 ⊤ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf := modular_of_inert_strictTrace 5 (by decide : ¬ 5 ∣ 216) inert216 strictTrace216T5
  have hg := two_le_genus_gamma0_of_gt_200 216 (by decide)
  rw [← genus_top] at hg
  exact ⟨(fourier_all_modular_iff 216 ⊤ IsAlgClosed.lift hg).mp (hf IsAlgClosed.lift), hf⟩

theorem all_inert_both (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    {fs : List (ℕ × ℕ)} (ht : allInert N ℓ fs) (htr : StrictTraceDelta N ℓ) :
    both N Δ := by
  have hf := modular_of_all_inert Δ ℓ hg hs ht htr
  have g := two_le_genus_gamma0_of_gt_200 N hn
  have h := genus_gammaDelta_ge_index N Δ hs (by omega)
  have hp := Nat.mul_pos Δ.index_pos (show 0 < Analytic.genus (Gamma0 N) - 1 by omega)
  exact ⟨(fourier_all_modular_iff N Δ IsAlgClosed.lift (by omega)).mp (hf IsAlgClosed.lift), hf⟩

/-- All signed diamond quotients at the four prime powers in the list. -/
theorem primePower_both (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hm : N = 243 ∨ N = 256 ∨ N = 512 ∨ N = 1024) : both N Δ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases hm with rfl | rfl | rfl | rfl
  · exact all_inert_both Δ hs (by decide) 2 (by decide) allInert243 strictTraceDelta_243_2
  · exact all_inert_both Δ hs (by decide) 7 (by decide) allInert256 strictTraceDelta_256_7
  · exact all_inert_both Δ hs (by decide) 7 (by decide) allInert512 strictTraceDelta_512_7
  · exact all_inert_both Δ hs (by decide) 7 (by decide) allInert1024
      (strictTraceDelta_of_dvd (by decide : 256 ∣ 1024) (by decide) strictTraceDelta_256_7)

theorem ordinary_exceptional_both (hn : 200 < N) (hm : N ∈ exactLevels) : both N H₀ := by
  rcases ordinary_cases hm with h | h
  · exact ordinary_cm_both hn h
  · exact primePower_both H₀ (Subgroup.mem_top _) (by tauto)

#print axioms proposition71c
#print axioms above200_of_perDelta
#print axioms ordinary_216_inert
#print axioms all_inert_both
#print axioms primePower_both
#print axioms ordinary_exceptional_both
#print axioms ordinary_cases
#print axioms ordinary_cm_bound
#print axioms ordinary_cm_both

end
end Paper60.OggPort.Scan
