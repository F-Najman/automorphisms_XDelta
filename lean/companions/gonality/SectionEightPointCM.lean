import SectionEightFullCount
import CheckEightCertificates

/-! # Joint CM and point-count bounds in Section 8

Combine the 123 original uniform levels with 28 further uniform levels
and the 19 levels with a kernel-by-kernel calculation. An explicit quota
at each level prevents overlap between the three counts.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open Paper60.SectionEight SectionSeven IndependentWork.GenusEnumeration
open Paper60.GonalityBridge Paper60.Levels
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

def pointCM (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) : Prop :=
  pointCountBound n H.index ∧
  2 * Module.finrank ℂ (cmSubspaceDelta n H) + 1 < Analytic.genus (gammaDelta n H)

variable {n : ℕ} [NeZero n]

theorem uniform_le_pointCM
    (h : ∀ H : Subgroup (ZMod n)ˣ, -1 ∈ H →
      2 * Module.finrank ℂ (cmSubspaceDelta n H) + 1 < Analytic.genus (gammaDelta n H)) :
    signedPassingCount n ≤ countWith pointCM n := by
  unfold signedPassingCount countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance,
    δ.2.2.2, h δ.val δ.2.1⟩) ?_
  intro _ _ he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

theorem certified_le_pointCM (n : ℕ) [NeZero n] :
    Kernel.certifiedCount false n ≤ countWith pointCM n := by
  unfold Kernel.certifiedCount countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance,
    δ.2.2.2.1.resolve_left (by decide), δ.2.2.2.2⟩) ?_
  intro _ _ he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

theorem pointCM_le_full (n : ℕ) [NeZero n] : countWith pointCM n ≤ countWith fullTest n := by
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne n)
  unfold countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance,
    leastMissingPrime n, hp, hg, Or.inl ⟨δ.2.2.2.choose_spec.2, Or.inl
      (strict_gammaDelta_of_pointCount δ.val δ.2.1 δ.2.2.2.choose_spec.1)⟩⟩) ?_
  intro _ _ he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

theorem point_partition :
    eightUniform.length = 28 ∧
    (smallLevels ++ eightUniform ++ Kernel.levels).Nodup ∧
    (eightUniform.map Kernel.quota).sum = 234 ∧
    ((List.range' 13 188).all fun k => decide (k ∈ smallLevels ∨ k ∈ eightUniform ∨
      k ∈ Kernel.levels ∨ Kernel.quota k = 0)) = true := by decide +kernel

theorem point_quota (h1 : 13 ≤ n) (h2 : n ≤ 200) :
    Kernel.quota n ≤ countWith pointCM n := by
  have ha := of_decide_eq_true (List.all_eq_true.mp point_partition.2.2.2 n
    (List.mem_range'_1.mpr ⟨h1, by omega⟩))
  have hq : Kernel.quota n ≤ signedPassingCount n := by
    rw [signedPassingCount_eq_table h1 h2]
    exact Nat.sub_le _ _
  rcases ha with hu | hu | hk | he
  · exact hq.trans (uniform_le_pointCM (cm_small n hu))
  · exact hq.trans (uniform_le_pointCM (fun H hs => cm_eightUniform H hs hu))
  · exact (Kernel.quota_le h1 h2 hk).trans (certified_le_pointCM n)
  · rw [he]
    exact Nat.zero_le _

theorem small_point_cm : 976 ≤ ∑ n ∈ Finset.Icc 13 200, countWith pointCM n := by
  rw [← show (∑ n ∈ Finset.Icc 13 200, Kernel.quota n) = 976 by decide +kernel]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  let : NeZero n := ⟨by omega⟩
  exact point_quota h1 h2

/-- Level 105 contributes one extra subgroup via the trace at 11. -/
def baseQuota (n : ℕ) := if n = 105 then 16 else Kernel.quota n

theorem base_le_full (h1 : 13 ≤ n) (h2 : n ≤ 200) :
    baseQuota n ≤ countWith fullTest n := by
  unfold baseQuota
  split
  · next he =>
    subst n
    exact level105_either.trans (either_le_full 105 (cm_small 105 mem_smallLevels_105))
  · exact (point_quota h1 h2).trans (pointCM_le_full n)

theorem base_full_count : 977 ≤ ∑ n ∈ Finset.Icc 13 200, countWith fullTest n := by
  rw [← show (∑ n ∈ Finset.Icc 13 200, baseQuota n) = 977 by decide +kernel]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  let : NeZero n := ⟨by omega⟩
  exact base_le_full h1 h2

#print axioms point_partition
#print axioms point_quota
#print axioms small_point_cm
#print axioms base_full_count
end Paper60.OggPort.Scan
