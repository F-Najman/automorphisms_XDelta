import PDCensus
import PDFibers
import PDParity
import PDStatement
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

deriving instance DecidableEq for Row

def massAt (l : List Row) (r : Row) : ℕ :=
  (l.map fun e => if r.mask &&& e.mask == r.mask then e.mass else 0).sum

def scoreAt (l : List Row) (r : Row) : ℤ :=
  (l.map fun e => if r.mask &&& e.mask == r.mask then (e.mass : ℤ) * e.score else 0).sum

def kernelScore (n : ℕ) (fs : List (ℕ × ℕ)) (u m : ℕ) : ℤ :=
  evalScore n fs (Kernel.codesB fs (Kernel.conductor n m 1) (Kernel.conductor n m 2)
    (if m.testBit u then 0 else 1))

/-- The arithmetic data are checked against the exact kernel and the actual genus,
separately from the completeness proof for the list. -/
structure Verified (n : ℕ) (l : List Row) : Prop extends Census n l where
  bound : n ≤ 10^7
  values : ∀ r ∈ l, r.g = Kernel.genusB n r.mask r.size
  masses : ∀ r ∈ l, massAt l r = n.totient / r.size
  scores : ∃ fs u, FacOK n fs ∧ (discGen n fs).Nodup ∧ parityOK n u = true ∧
    ∀ r ∈ l, r.mass ≠ 0 → r.score = kernelScore n fs u r.mask

namespace Census
variable {l : List Row} (c : Census N l)
include c in
omit [NeZero N] in
theorem unique_rows : l.Nodup := List.Nodup.of_map _ c.nodup

theorem sum_over {A : Type} [AddCommMonoid A] (i : Index l) (f : Row → A) :
    (l.map fun e => if i.val.mask &&& e.mask == i.val.mask then f e else 0).sum =
      ∑ j : Index l, if group c i ≤ group c j then f j.val else 0 := by
  have hall : l.attach.toFinset = (Finset.univ : Finset (Index l)) := by ext; simp
  rw [← hall, List.sum_toFinset _ c.unique_rows.attach, ← List.attach_map_val]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [group, Kernel.le_mask_iff, beq_iff_eq]

theorem signed (i : Index l) : (-1 : (ZMod N)ˣ) ∈ c.group i := neg_one_mem_maskSub _

end Census
open Census

namespace Verified
variable {l : List Row} (c : Verified N l)
local notation "grp" => c.toCensus.group

theorem sum_score (i : Index l) :
    (∑ χ : deltaCharacters (grp i), paperScore N (code N χ.val)) = scoreAt l i.val := by
  have hmass (j : Index l) :
      (∑ k : Index l, if grp j ≤ grp k then k.val.mass else 0) = (grp j).index := by
    rw [← c.toCensus.sum_over j Row.mass, c.toCensus.index j]
    exact c.masses _ j.property
  obtain ⟨fs,u,hf,hnd,hu,hs⟩ := c.scores
  rw [scoreAt, c.toCensus.sum_over i (fun r => (r.mass : ℤ) * r.score)]
  apply integer_sum _ c.toCensus.injective c.toCensus.signed c.toCensus.complete
    (fun j => j.val.mass) (fun j => j.val.score) (fun χ => paperScore N (code N χ)) hmass _ i
  intro j hw χ hk
  rw [evalScore_eq c.bound hf hnd]
  change evalScore N fs (typesOf fs χ) = j.val.score
  rw [exact_codes hf (c.valid _ j.property) hu χ hk, hs _ j.property hw]
  rfl

theorem perDelta_iff (i : Index l) :
    perDelta (grp i) ↔ 2 * scoreAt l i.val - (i.val.g : ℤ) < -1 := by
  have he : i.val.g = Analytic.genus (gammaDelta N (grp i)) := by
    rw [c.values _ i.property,c.size _ i.property]
    exact Kernel.genusB_eq _
  rw [perDelta,excess_eq,c.sum_score,he]

#print axioms perDelta_iff
end Verified

end Paper60.OggPort.Scan.Exact
