import CheckEightScan
import CheckEightSharper192

/-! # The 19 remaining levels with positive point-count totals

Every row checks the factorization, multiplicities and the number of
subgroups passing the combined criterion. The last row uses a newform
bound in addition to the local character calculation.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 25000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Kernel
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

open Paper60.SectionEight

def improve (n : ℕ) (fs : Rows) : Improvement := fun cs b =>
  if n = 192 ∧ fs = [(2,6),(3,1)] ∧ cs = [1,3] then min b 9 else b

theorem improve_sound (fs : Rows) : Sound N fs (improve N fs) := by
  intro χ he b hb
  unfold improve
  split
  · next h =>
    rcases h with ⟨rfl,rfl,h⟩
    exact le_min hb (cm_192_of_type χ he h)
  · exact hb

abbrev Record := ℕ × Rows × ℕ × ℕ

def checkRow (r : Record) : Bool :=
  certified false r.1 r.2.1 r.2.2.1 r.2.2.2 (improve r.1 r.2.1)

private def part0 : List Record :=
  [(33, [(3,1),(11,1)], 0, 1),
   (40, [(2,3),(5,1)], 0, 1),
   (45, [(3,2),(5,1)], 0, 2),
   (49, [(7,2)], 1, 2),
   (54, [(2,1),(3,3)], 2, 1),
   (56, [(2,3),(7,1)], 0, 4)]

private theorem certified0 : part0.all checkRow = true := by decide +kernel

private def part1 : List Record :=
  [(63, [(3,2),(7,1)], 0, 6),
   (64, [(2,6)], 3, 2),
   (69, [(3,1),(23,1)], 0, 2),
   (72, [(2,3),(3,2)], 2, 1),
   (75, [(3,1),(5,2)], 0, 3),
   (81, [(3,4)], 2, 2)]

private theorem certified1 : part1.all checkRow = true := by decide +kernel

private def part2 : List Record :=
  [(96, [(2,5),(3,1)], 2, 4),
   (100, [(2,2),(5,2)], 0, 4),
   (108, [(2,2),(3,3)], 6, 3),
   (120, [(2,3),(3,1),(5,1)], 0, 8)]

private theorem certified2 : part2.all checkRow = true := by decide +kernel

private def part3 : List Record :=
  [(128, [(2,7)], 5, 4),
   (144, [(2,4),(3,2)], 4, 10)]

private theorem certified3 : part3.all checkRow = true := by decide +kernel

private def part4 : List Record :=
  [(192, [(2,6),(3,1)], 6, 10)]

private theorem certified4 : part4.all checkRow = true := by decide +kernel

def records : List Record := part0 ++ part1 ++ part2 ++ part3 ++ part4

theorem checked : records.all checkRow = true := by
  simp only [records, List.all_append, certified0, certified1, certified2, certified3,
    certified4, Bool.and_self]

def levels : List ℕ := records.map Prod.fst

def quota (n : ℕ) : ℕ :=
  passingTable.getD (n - 13) 0 - (if n = 75 ∨ n = 144 then 1 else 0)

theorem quota_spec :
    levels.Nodup ∧ levels.length = 19 ∧ (levels.map quota).sum = 70 ∧
    (records.all fun r => r.2.2.2 == quota r.1) = true := by decide +kernel

theorem quota_le (h1 : 13 ≤ N) (h2 : N ≤ 200) (hm : N ∈ levels) :
    quota N ≤ certifiedCount false N := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  have he := List.all_eq_true.mp checked r hr
  have hq := List.all_eq_true.mp quota_spec.2.2.2 r hr
  rw [← beq_iff_eq.mp hq]
  exact certified_le h1 h2 (improve_sound r.2.1) he

#print axioms checked
#print axioms quota_spec
#print axioms quota_le
end Paper60.OggPort.Scan.Kernel
