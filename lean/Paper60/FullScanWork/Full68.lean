import Paper60.FullScanTargets
import Paper60.FullScanWork.SmallDFS
import Paper60.FullScanWork.Coprime210
import Paper60.FullScanWork.Data.Small
import Paper60.FullScanWork.Data.KapAll
import Paper60.FullScanWork.Data.Oracle

/-! # Proposition 6.8: the complete real scan

The candidates `n ≥ 2` with `G(n) ≥ 1` are exactly `2,370,285` numbers, the largest being
`266,378,112,000`.

Certificate structure:
* `Data.table` : verified table of the primes `11 … 60013` (`Data.table_ok`);
* `Data.small` : verified entries for `2, 3, 5, 7` (`small_ok`, `SmallEnt.smallOK_sound`);
* `Data.oracle` : `5671` pairs `(state, summary)`; each is certified by a kernel run of the
  large-prime DFS `chkL` on the verified table (`Data.oracle_shards`, `chkL_sound`);
* `runS` : one kernel run of the small-prime DFS `chkS`, which uses the oracle for the
  large-prime subtrees; `chkS_sound` turns it into the exact count and maximum. -/

namespace Paper60.FullScanWork.Full68

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.NodeSound
open Paper60.FullScanWork.DFSSound Paper60.FullScanWork.CheckerS Paper60.FullScanWork.SmallEnt
open Paper60.FullScanWork.SmallSound

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem small_ok : smallOK Data.small = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem runS :
    (chkS Data.small rootSt Data.oracle).map Prod.fst = some (2370285, 266378112000) := by
  decide +kernel

theorem oracle_all : Data.oracle.all (fun o => chkL 100000 o.1 Data.table == some o.2) = true := by
  have h := Data.oracle_shards
  simp only [Data.oracle, List.all_append, h, Bool.and_self]

theorem oracle_sem : OrcSem Data.oracle := by
  intro z hz x hs hx
  have h1 : chkL 100000 z.1 Data.table = some z.2 := by
    have := List.all_eq_true.mp oracle_all z hz
    exact beq_iff_eq.mp this
  have hh := Coprime210.head
  cases hT : Data.table.head? with
  | none => rw [hT] at hh; simp at hh
  | some d =>
    rw [hT] at hh
    simp only [Option.map_some, Option.some.injEq] at hh
    rw [← hh]
    exact chkL_sound_head h1 Data.table_ok hs hT (fun p hp hpd => by rw [hh]; exact hx p hp hpd)

theorem chain : ChainP [2, 3, 5, 7] := by
  simp only [ChainP]; norm_num

theorem inv_one (P : List ℕ) : Inv 1 P := fun q hq hqd =>
  absurd (Nat.le_of_dvd one_pos hqd) (by have := hq.two_le; omega)

theorem summ : Summ (MSS 1 [2, 3, 5, 7]) (2370285, 266378112000) := by
  obtain ⟨hR, hmap⟩ := smallOK_sound small_ok Data.small_kap
  have hrun := runS
  cases hres : chkS Data.small rootSt Data.oracle with
  | none => rw [hres] at hrun; simp at hrun
  | some q =>
    obtain ⟨a, o⟩ := q
    rw [hres] at hrun
    have ha : a = (2370285, 266378112000) := by simpa using hrun
    have h := (chkS_sound Data.small hR (by rw [hmap]; exact chain) rootSt 1 Data.oracle a o hres
      root_ok (by rw [hmap]; exact inv_one _) oracle_sem).1
    rw [hmap] at h
    rw [← ha]; exact h

/-- Every prime is `2, 3, 5, 7` or at least `11`. -/
theorem cand_eq : candidates = MSS 1 [2, 3, 5, 7] := by
  ext n
  simp only [candidates, MSS, Set.mem_setOf_eq, one_mul]
  constructor
  · rintro ⟨h2, hG⟩
    refine ⟨by omega, ?_, hG⟩
    intro q hq _
    by_cases h : 11 ≤ q
    · exact Or.inr h
    · left
      have := hq.two_le
      interval_cases q <;> first | decide | (exfalso; revert hq; norm_num)
  · rintro ⟨h1, _, hG⟩; exact ⟨by omega, hG⟩

theorem result : Paper60.FullScanSpec.Goal.Full68 := by
  have hs := summ
  rw [← cand_eq] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have h1' : candidates.encard = ((2370285 : ℕ) : ℕ∞) := h1
  have hfin : candidates.Finite := Set.finite_of_encard_eq_coe h1'
  refine ⟨hfin.toFinset, fun n => hfin.mem_toFinset, ?_, ?_⟩
  · have h4 : (hfin.toFinset : Set ℕ).encard = ((2370285 : ℕ) : ℕ∞) := by
      rw [hfin.coe_toFinset]; exact h1'
    rw [Set.encard_coe_eq_coe_finsetCard] at h4
    exact_mod_cast h4
  · rw [hfin.coe_toFinset]
    refine ⟨?_, fun m hm => h2 m hm⟩
    rcases h3 with h | ⟨h, _⟩
    · exact h
    · rw [h] at h1'; simp at h1'

end Paper60.FullScanWork.Full68
