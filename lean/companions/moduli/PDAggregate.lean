import PDReport
import Paper60.Levels

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Exact
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanSpec FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N]

abbrev Records := List (ℕ × List ℕ)
def Reports (t : Records) : Prop := ∀ r ∈ t, Report r.1 r.2
theorem reports_nil : Reports [] := by simp [Reports]
theorem reports_cons {n : ℕ} {a : List ℕ} {t : Records}
    (h : Report n a) (hs : Reports t) : Reports ((n,a) :: t) := by
  intro r hr
  rcases List.mem_cons.mp hr with he | hm
  · subst r; exact h
  · exact hs r hm

def totals (t : Records) (j : ℕ) :=
  (t.map fun r => (r.2.filter fun k => j == 0 || k == j).length).sum

def zeros (t : Records) : List ℕ := (t.filter fun r => r.2.length == 0).map Prod.fst

def finalCheck (t : Records) : Bool :=
  levels == t.map Prod.fst && totals t 0 == 63 &&
  (t.filter fun r => r.2.length != 0).length == 26 &&
  (zeros t).length == 29 && (zeros t).contains 6912 &&
  (t.all fun r => r.2.all fun j => j == 2 || j == 3 || j == 4) &&
  totals t 2 == 46 && totals t 3 == 2 && totals t 4 == 15

theorem aggregate {t : Records} (h : Reports t) (ht : finalCheck t = true) :
    Proposition610 := by
  simp only [finalCheck,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,ha⟩,hb⟩,hg⟩,h69⟩,hs⟩,h2⟩,h3⟩,h4⟩ := ht
  have hc (j : ℕ) : (levels.map fun n => count n j).sum = totals t j := by
    rw [hl,List.map_map,totals]
    exact congrArg List.sum (List.map_congr_left (fun r hr => h r hr j))
  have hz (r : ℕ × List ℕ) (hr : r ∈ t) : count r.1 0 = r.2.length := by
    simpa using h r hr 0
  have good : goodLevels = zeros t := by
    rw [goodLevels,hl,List.filter_map,zeros]
    apply congrArg (List.map Prod.fst)
    apply List.filter_congr
    intro r hr
    simp only [Function.comp_apply,hz r hr]
  have bad : badLevels.length = 26 := by
    rw [badLevels,hl,List.filter_map,List.length_map,← hb]
    apply congrArg List.length
    apply List.filter_congr
    intro r hr
    simp only [Function.comp_apply,hz r hr]
  refine ⟨by decide +kernel,by decide +kernel,(hc 0).trans ha,bad,?_,?_,?_,?_,
    (hc 2).trans h2,(hc 3).trans h3,(hc 4).trans h4⟩
  · rw [good]; exact hg
  · rw [good]; exact h69
  · intro n hn
    exact pass_of_zero (beq_iff_eq.mp (List.mem_filter.mp hn).2)
  · intro n hn inst Δ hΔ
    rw [hl] at hn
    obtain ⟨r, hr, hn⟩ := List.mem_map.mp hn
    have hp := count_pos hΔ Δ.index (.inr rfl)
    subst n
    rw [h r hr] at hp
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hp)
    obtain ⟨hj,hj'⟩ := List.mem_filter.mp hj
    have hn0 : Δ.index ≠ 0 := by have := hΔ.2.1; omega
    simp only [Bool.or_eq_true,beq_iff_eq,hn0,false_or] at hj'
    subst j
    exact or_assoc.mp (hs r hr _ hj)

end Paper60.OggPort.Scan.Exact
