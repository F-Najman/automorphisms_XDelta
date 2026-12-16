import SectionEightPointCM
import CheckEightInert
import CheckEightTransfer
import CheckEightMixed

/-! # The complete good-prime tests certified in Section 8

Use a single lower bound at each level, even when several tests apply.
The resulting list of levels is an upper bound on the support of the
remaining exclusion problem. It does not assert failure of any test.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionEight
open SectionSeven IndependentWork.GenusEnumeration

namespace Scan

variable {n : ℕ} [NeZero n]

theorem transfer_levels :
    (eightTransfer.all fun k => decide (k ∈ smallLevels ∨ k ∈ eightUniform)) = true := by
  decide +kernel

theorem transfer_full (hm : n ∈ eightTransfer) (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H) :
    passesFull H := by
  obtain ⟨p,hp,hg,ht⟩ := eightTransfer_witness hm
  refine ⟨p,hp,hg,Or.inl ⟨?_,Or.inr ht⟩⟩
  rcases of_decide_eq_true (List.all_eq_true.mp transfer_levels n hm) with h | h
  · exact cm_small n h H hs
  · exact cm_eightUniform H hs h

theorem cm_trace_le_full (h : HasStrictTrace n) :
    Kernel.certifiedCount true n ≤ countWith fullTest n := by
  obtain ⟨p,hp,hg,ht⟩ := h
  unfold Kernel.certifiedCount countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance,
    p,hp,hg,Or.inl ⟨δ.2.2.2.2,Or.inr ht⟩⟩) ?_
  intro _ _ he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

def eligibleCount (n : ℕ) : ℕ := countTable.getD (n - 13) 0

def fullQuota (n : ℕ) : ℕ :=
  if n ∈ eightInert ∨ n ∈ eightTransfer then eligibleCount n
  else if n ∈ Kernel.traceLevels then Kernel.traceQuota n else baseQuota n

theorem full_quota (h1 : 13 ≤ n) (h2 : n ≤ 200) : fullQuota n ≤ countWith fullTest n := by
  unfold fullQuota
  split
  · next h =>
    unfold eligibleCount
    rw [← genusTwoCount_eq_countTable h1 h2]
    apply all_le_full
    rcases h with hi | ht
    · exact fun H hs => passes_of_inert H hs (eightInert_witness hi)
    · exact transfer_full ht
  · split
    · next hm => exact (Kernel.traceQuota_le hm).trans (cm_trace_le_full (Kernel.trace_levels hm))
    · exact base_le_full h1 h2

theorem trace_accounting :
    (eightInert ++ eightTransfer ++ Kernel.traceLevels).Nodup ∧
    eightInert.length = 87 ∧ (eightInert.map eligibleCount).sum = 656 ∧
    (eightInert.map baseQuota).sum = 493 ∧
    eightTransfer.length = 30 ∧ (eightTransfer.map eligibleCount).sum = 340 ∧
    (eightTransfer.map baseQuota).sum = 270 ∧
    (Kernel.traceLevels.map Kernel.traceQuota).sum = 47 ∧
    (Kernel.traceLevels.map baseQuota).sum = 23 := by decide +kernel

theorem quota_checked : (∑ n ∈ Finset.Icc 13 200, fullQuota n) = 1234 := by decide +kernel

theorem small_full_count : 1234 ≤ ∑ n ∈ Finset.Icc 13 200, countWith fullTest n := by
  rw [← quota_checked]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  let : NeZero n := ⟨by omega⟩
  exact full_quota h1 h2

theorem small_both_count : 1234 ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n := by
  apply small_full_count.trans
  refine Finset.sum_le_sum fun n hn => ?_
  have h1 := (Finset.mem_Icc.mp hn).1
  let : NeZero n := ⟨by omega⟩
  exact fullTest_le_modular n

theorem remaining_count_le : (∑ n ∈ Finset.Icc 13 200, countWith residual n) ≤ 210 :=
  residual_of_full small_full_count

def leftLevels : List ℕ :=
  (List.range' 13 188).filter fun n => decide (fullQuota n < eligibleCount n)

theorem leftLevels_eq : leftLevels =
    [13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,
     39,40,42,43,44,45,48,49,50,54,56,57,60,61,63,64,66,68,69,72,75,78,80,81,
     84,88,90,93,96,98,100,102,108,112,114,117,120,125,128,144,150,160,192,200] := by
  decide +kernel

theorem leftLevels_spec : leftLevels.Nodup ∧ leftLevels.length = 68 := by
  rw [leftLevels_eq]
  decide +kernel

theorem residual_mem (h1 : 13 ≤ n) (h2 : n ≤ 200) (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H)
    (hg : 2 ≤ Analytic.genus (gammaDelta n H)) (hr : residual n H) : n ∈ leftLevels := by
  have hp : 1 ≤ countWith residual n := by
    unfold countWith
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨⟨H,hs,⟨inferInstance,hg⟩,inferInstance,hr⟩⟩,inferInstance⟩
  have hc := counts_le n
  rw [genusTwoCount_eq_countTable h1 h2] at hc
  have := full_quota h1 h2
  refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨h1, by omega⟩, decide_eq_true ?_⟩
  unfold eligibleCount
  omega

#print axioms transfer_full
#print axioms cm_trace_le_full
#print axioms full_quota
#print axioms trace_accounting
#print axioms quota_checked
#print axioms small_full_count
#print axioms small_both_count
#print axioms remaining_count_le
#print axioms leftLevels_eq
#print axioms leftLevels_spec
#print axioms residual_mem

end Scan

local notation "ℚbar" => AlgebraicClosure ℚ

/-- Only the residual pairs at the 68 displayed levels need an exclusion proof. -/
def RemainingExclusion (ι : ℚbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ), n ∈ Scan.leftLevels → -1 ∈ H →
    2 ≤ genusFF ℚbar (xHFunctionFieldBar n H) → ¬ IsExceptionalLevel n H →
    ¬ Scan.passesFull H → ∀ a, IsFourierModular n H ι a

theorem theorem11_iff_remaining (ι : ℚbar →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ RemainingExclusion ι := by
  rw [theorem11_iff_residual ι]
  constructor
  · intro h n _ H hm hs hg he hf
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp (List.mem_filter.mp hm).1
    exact h n H h1 (by omega) hs hg he hf
  · intro h n _ H h1 h2 hs hg he hf
    have hg' := hg
    rw [genusFF_eq_analyticGenus] at hg'
    exact h n H (Scan.residual_mem h1 h2 H hs hg' ⟨he,hf⟩) hs hg he hf

#print axioms theorem11_iff_remaining
end Paper60.OggPort
