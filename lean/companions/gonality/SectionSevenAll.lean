import SectionScanOrdinary
import CheckDeltaWeak
import CheckDeltaAdjustedLevels
import CheckDeltaPair
import CheckDeltaOdd
import CheckDeltaSeventy
import CheckScanInertTransfer

/-! # Section 7 for every signed subgroup above 200

Use the covering genus inequality to sum the CM estimates on characters.
For the remaining levels it suffices to find a good prime inert in every
possible CM field and to prove the strict trace inequality at that prime.
Both arguments are uniform in the subgroup.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke Paper60.GonalityBridge Paper60.Levels Paper60.SectionSeven
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

namespace Scan

def scoreLevels : List ℕ :=
  [207, 213, 240, 279, 285, 351, 392, 429, 480, 504, 640, 720, 756, 784, 800, 1080, 1440]

def unitLevels : List ℕ :=
  [216, 225, 252, 300, 320, 324, 336, 360, 375, 400, 600, 648, 675]

def commonPrimeLevels : List ℕ :=
  [243, 256, 384, 512, 1024] ++ additionalLevels

/-- This partition is a different computation from the paper's enumeration
of subgroups which fail the original sufficient inequality. -/
theorem partition_checked :
    scoreLevels.length = 17 ∧ unitLevels.length = 13 ∧ commonPrimeLevels.length = 28 ∧
    (scoreLevels ++ unitLevels ++ commonPrimeLevels).Nodup ∧
    exactLevels.length = 58 ∧
    (exactLevels.all fun n => decide (n ∈ scoreLevels ∨ n ∈ unitLevels ∨ n ∈ commonPrimeLevels)) = true := by
  decide +kernel

omit [NeZero N] in
theorem split_exceptional (h : N ∈ exactLevels) :
    N ∈ scoreLevels ∨ N ∈ unitLevels ∨ N ∈ commonPrimeLevels := by
  exact of_decide_eq_true (List.all_eq_true.mp partition_checked.2.2.2.2.2 _ h)

/-- Here the original character score already suffices. -/
theorem perDelta_scores (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hm : N ∈ scoreLevels) : perDelta Δ := by
  simp only [scoreLevels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact perDelta_207 Δ hs
  · exact perDelta_213 Δ hs
  · exact perDelta_240 Δ hs
  · exact perDelta_279 Δ hs
  · exact perDelta_285 Δ hs
  · exact perDelta_351 Δ hs
  · exact perDelta_392 Δ hs
  · exact perDelta_429 Δ hs
  · exact perDelta_480 Δ hs
  · exact perDelta_504 Δ hs
  · exact perDelta_640 Δ hs
  · exact perDelta_720 Δ hs
  · exact perDelta_756 Δ hs
  · exact perDelta_784 Δ hs
  · exact perDelta_800 Δ hs
  · exact perDelta_1080 Δ hs
  · exact perDelta_1440 Δ hs

theorem cm_units (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hm : N ∈ unitLevels) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  simp only [unitLevels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact cm_all_216 Δ hs
  · exact cm_all_225 Δ hs
  · exact cm_all_252 Δ hs
  · exact cm_all_300 Δ hs
  · exact cm_all_320 Δ hs
  · exact cm_all_324 Δ hs
  · exact cm_all_336 Δ hs
  · exact cm_all_360 Δ hs
  · exact cm_all_375 Δ hs
  · exact cm_all_400 Δ hs
  · exact cm_all_600 Δ hs
  · exact cm_all_648 Δ hs
  · exact cm_all_675 Δ hs

def inertWitness (n : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (fs : List (ℕ × ℕ)), ℓ.Prime ∧ ¬ ℓ ∣ n ∧ allInert n ℓ fs ∧ StrictTraceDelta n ℓ

omit [NeZero N] in
theorem common_witness (hm : N ∈ commonPrimeLevels) : inertWitness N := by
  rw [commonPrimeLevels, List.mem_append] at hm
  rcases hm with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, _, Nat.prime_two, by decide, allInert243, strictTraceDelta_243_2⟩
    · exact ⟨7, _, by decide, by decide, allInert256, strictTraceDelta_256_7⟩
    · exact ⟨23, _, by decide, by decide, allInert384, strictTrace384T23⟩
    · exact ⟨7, _, by decide, by decide, allInert512, strictTraceDelta_512_7⟩
    · exact ⟨7, _, by decide, by decide, allInert1024,
        strictTraceDelta_of_dvd (by decide : 256 ∣ 1024) (by decide) strictTraceDelta_256_7⟩
  · exact additional_witness h

omit [NeZero N] in
/-- Independent part (b) certificates at four of the unit levels. -/
theorem further_witness (hm : N ∈ [225, 300, 648, 675]) : inertWitness N := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨11, _, by decide, by decide, allInert225T11, strictTrace225T11⟩
  · exact ⟨11, _, by decide, by decide, allInert300T11, strictTrace300T11⟩
  · exact ⟨23, _, by decide, by decide, allInert648, strictTrace648T23⟩
  · exact ⟨11, _, by decide, by decide, allInert675T11, strictTrace675T11⟩

/-- The full good-prime alternative. The first branch combines the
dimension condition with (a) or (c). The second is exactly (b). -/
def passesFull : Prop :=
  ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ N ∧
    ((2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) ∧
        gonalityOrTrace Δ ℓ) ∨
      ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)

theorem passes_of_inert (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (h : inertWitness N) :
    passesFull Δ := by
  obtain ⟨ℓ, fs, hp, hg, hi, ht⟩ := h
  let : Fact ℓ.Prime := ⟨hp⟩
  refine ⟨ℓ, hp, hg, Or.inr ?_⟩
  have htr := (ht (hp.coprime_iff_not_dvd.mpr hg) Δ).1
  rw [← classicalNorms_sum Δ ℓ hg, cm_norm_zero_all Δ ℓ hg hs hi, add_zero] at htr
  rwa [cm_norm_zero_all Δ ℓ hg hs hi, sub_zero]

/-- Proposition 7.1, with no restriction on the index, squarefreeness or level
list. The particular prime and the proof of its inequality can differ from
the finite scan in the paper. -/
theorem proposition71 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) : passesFull Δ := by
  by_cases hm : N ∈ commonPrimeLevels
  · exact passes_of_inert Δ hs (common_witness hm)
  have hc : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 <
      Analytic.genus (gammaDelta N Δ) := by
    by_cases hx : N ∈ exactLevels
    · rcases split_exceptional hx with h | h | h
      · exact cm_of_perDelta Δ hs (perDelta_scores Δ hs h)
      · exact cm_units Δ hs h
      · exact (hm h).elim
    · exact Ribet.sectionSeven N hn hx Δ hs
  obtain ⟨p, hp, hg, ht⟩ := sectionSeven_complete Δ hs hn
  exact ⟨p, hp, hg, Or.inl ⟨hc, ht⟩⟩

theorem genus_ge_two (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    2 ≤ Analytic.genus (gammaDelta N Δ) := by
  have g := two_le_genus_gamma0_of_gt_200 N hn
  have h := genus_gammaDelta_ge_index N Δ hs (by omega)
  have hp := Nat.mul_pos Δ.index_pos
    (show 0 < Analytic.genus (CongruenceSubgroup.Gamma0 N) - 1 by omega)
  omega

theorem both_of_full (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (h : passesFull Δ) : both N Δ := by
  obtain ⟨ℓ, hp, hgood, h⟩ := h
  let : Fact ℓ.Prime := ⟨hp⟩
  rcases h with ⟨hc, halt⟩ | hdiff
  · exact both_of_cm_and_either Δ hs hc ⟨ℓ, hp, hgood, halt⟩
  · have hf (ι : ℚbar →ₐ[ℚ] ℂ) := modular_of_norm_difference Δ ℓ hgood ι hs hdiff
    exact ⟨(fourier_all_modular_iff N Δ IsAlgClosed.lift hg).mp (hf IsAlgClosed.lift), hf⟩

end Scan

/-- Theorem 1.1 at every level above 200, for the compact curves and
their arithmetic Fourier fields, uniformly in the embedding. -/
theorem modular_above200_all (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) : Scan.both N Δ :=
  Scan.both_of_full Δ hs (Scan.genus_ge_two Δ hs hn) (Scan.proposition71 Δ hs hn)

#print axioms Scan.partition_checked
#print axioms Scan.perDelta_scores
#print axioms Scan.cm_units
#print axioms Scan.common_witness
#print axioms Scan.further_witness
#print axioms Scan.proposition71
#print axioms Scan.both_of_full
#print axioms modular_above200_all

end
end Paper60.OggPort
