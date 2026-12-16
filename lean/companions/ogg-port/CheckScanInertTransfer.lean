import CheckScanAllInert
import CheckScanMixed
import CheckScanEleven
import CheckScanInert11T2
import CheckScanInert24T23
import CheckScanInert48T23
import CheckScanInert63T5
import CheckScanInert72T23

/-! # The common inert prime test on twenty-three further levels

At 23 the eigenvalues on the chosen forms are −8 at level 24 and 8
at levels 48 and 72. At least ten independent old copies contribute
640, strictly more than 576. At the odd levels and multiples of 63 we
use the indicated smaller primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace Paper60.OggPort.Scan
open Paper60.SectionSeven Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open CongruenceSubgroup IndependentWork.HeckeInclusion

theorem strictTrace23 {M N : ℕ} [NeZero M] [NeZero N]
    (he : ∃ f : SH (Gamma0 M), f ≠ 0 ∧ heckeGamma0 M 23 f = ((8 : ℝ) : ℂ) • f)
    (h24 : 24 ∣ N) (hm : M ∣ N) (hg : Nat.Coprime 23 N)
    (hc : 10 ≤ (N / 24).divisors.card + (N / M).divisors.card) : StrictTraceDelta N 23 := by
  obtain ⟨f, hf, he₁⟩ := Inert24T23.eigen
  obtain ⟨g, hgn, he₂⟩ := he
  have hb := (CharacterHeckeWork.Hecke1440.trace_sq_ge_of_two_eigen
    h24 hm (by decide : Nat.Prime 23) hg hf hgn he₁ he₂ (by norm_num)).1
  have hc' : (10 : ℝ) ≤ ((N / 24).divisors.card : ℝ) + ((N / M).divisors.card : ℝ) := by
    exact_mod_cast hc
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  norm_num at hb ⊢
  linarith

theorem strictTrace288T23 : StrictTraceDelta 288 23 :=
  strictTrace23 Inert48T23.eigen (by decide) (by decide) (by decide) (by decide +kernel)

theorem strictTrace432T23 : StrictTraceDelta 432 23 :=
  strictTrace23 Inert72T23.eigen (by decide) (by decide) (by decide) (by decide +kernel)

theorem strictTrace768T23 : StrictTraceDelta 768 23 :=
  strictTrace23 Inert48T23.eigen (by decide) (by decide) (by decide) (by decide +kernel)

theorem strictTrace363T2 : StrictTraceDelta 363 2 := by
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  exact lt_of_lt_of_le (by norm_num) Inert11T2.lowerBound363

theorem strictTrace378T5 : StrictTraceDelta 378 5 := by
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  exact lt_of_lt_of_le (by norm_num) Inert63T5.lowerBound378

theorem strictTrace441T5 : StrictTraceDelta 441 5 := by
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  exact lt_of_lt_of_le (by norm_num) Inert63T5.lowerBound441

theorem strictTrace567T5 : StrictTraceDelta 567 5 := by
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  exact lt_of_lt_of_le (by norm_num) Inert63T5.lowerBound567

def additionalLevels : List ℕ :=
  [288, 363, 378, 432, 441, 486, 540, 567, 576, 768, 864, 900,
    972, 1152, 1296, 1536, 1728, 2304, 2592, 3072, 3456, 4608, 6912]

theorem additional_witness {N : ℕ} (hm : N ∈ additionalLevels) :
    ∃ (ℓ : ℕ) (fs : List (ℕ × ℕ)), ℓ.Prime ∧ ¬ ℓ ∣ N ∧ allInert N ℓ fs ∧ StrictTraceDelta N ℓ := by
  simp only [additionalLevels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨23, [(2,5),(3,2)], by decide, by decide, by decide +kernel,
      strictTrace288T23⟩
  · exact ⟨2, [(3,1),(11,2)], by decide, by decide, by decide +kernel,
      strictTrace363T2⟩
  · exact ⟨5, [(2,1),(3,3),(7,1)], by decide, by decide, by decide +kernel,
      strictTrace378T5⟩
  · exact ⟨23, [(2,4),(3,3)], by decide, by decide, by decide +kernel,
      strictTrace432T23⟩
  · exact ⟨5, [(3,2),(7,2)], by decide, by decide, by decide +kernel,
      strictTrace441T5⟩
  · exact ⟨5, [(2,1),(3,5)], by decide, by decide, by decide +kernel,
      strictTrace486T5⟩
  · exact ⟨11, [(2,2),(3,3),(5,1)], by decide, by decide, by decide +kernel,
      strictTrace540T11⟩
  · exact ⟨5, [(3,4),(7,1)], by decide, by decide, by decide +kernel,
      strictTrace567T5⟩
  · exact ⟨23, [(2,6),(3,2)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 576) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,8),(3,1)], by decide, by decide, by decide +kernel,
      strictTrace768T23⟩
  · exact ⟨23, [(2,5),(3,3)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 864) (by decide) strictTrace288T23)⟩
  · exact ⟨11, [(2,2),(3,2),(5,2)], by decide, by decide, by decide +kernel,
      strictTrace900T11⟩
  · exact ⟨11, [(2,2),(3,5)], by decide, by decide, by decide +kernel,
      strictTrace972T11⟩
  · exact ⟨23, [(2,7),(3,2)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 1152) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,4),(3,4)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 432 ∣ 1296) (by decide) strictTrace432T23)⟩
  · exact ⟨23, [(2,9),(3,1)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 768 ∣ 1536) (by decide) strictTrace768T23)⟩
  · exact ⟨23, [(2,6),(3,3)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 1728) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,8),(3,2)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 2304) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,5),(3,4)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 2592) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,10),(3,1)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 768 ∣ 3072) (by decide) strictTrace768T23)⟩
  · exact ⟨23, [(2,7),(3,3)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 3456) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,9),(3,2)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 4608) (by decide) strictTrace288T23)⟩
  · exact ⟨23, [(2,8),(3,3)], by decide, by decide, by decide +kernel,
      (strictTraceDelta_of_dvd (by decide : 288 ∣ 6912) (by decide) strictTrace288T23)⟩

#print axioms strictTrace23
#print axioms strictTrace288T23
#print axioms strictTrace432T23
#print axioms strictTrace768T23
#print axioms additional_witness

end Paper60.OggPort.Scan
