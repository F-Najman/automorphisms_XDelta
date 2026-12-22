import PDReport
import PDValid
import PDGenus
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

structure Pack where
  n : ℕ
  phi : ℕ
  parity : ℕ
  fs : List (ℕ × ℕ)
  ps : List (ℕ × ℕ)
  rows : List Row

def Pack.header (d : Pack) : Bool :=
  let n := d.n
  decide (2 ≤ n ∧ n ≤ 10^7) &&
  facB n d.fs && facB d.phi d.ps &&
  d.phi == (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1) &&
  parityOK n d.parity && decide (discGen n d.fs).Nodup &&
  decide (d.rows.map Row.mask).Nodup && d.rows.any (fun r => r.mask == baseMask n) &&
  (List.range n).all fun x => !(baseMask n).testBit x || x == 1 || x == n-1

abbrev Witness := Row × List ℕ × List ℕ

def Pack.test (d : Pack) (w : Witness) : Bool :=
  let r := w.1
  validFast d.n r.mask w.2.1 w.2.2 && r.size == (bitsL d.n r.mask).length &&
    joins d.n d.ps d.rows r &&
    massAt d.rows r == d.phi / r.size &&
    (r.mass == 0 || r.score == kernelScore d.n d.fs d.parity r.mask) &&
    r.g == genus d.n r.mask r.size

def Pack.Batch (d : Pack) (b : List Row) : Prop :=
  ∀ r ∈ b, ∃ g t, d.test (r,g,t) = true

theorem batch (d : Pack) (b : List Witness) (hb : b.all d.test = true) :
    d.Batch (b.map Prod.fst) := by
  intro r hr
  obtain ⟨⟨r,g,t⟩,hm,rfl⟩ := List.mem_map.mp hr
  exact ⟨g,t,List.all_eq_true.mp hb _ hm⟩

theorem combine (d : Pack) {b b' : List Row} (hb : d.Batch b) (hb' : d.Batch b') :
    d.Batch (b ++ b') := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hb r) (hb' r)

theorem bits_length (n m : ℕ) : (bitsL n m).length = sizeB n m := by
  rw [← List.toFinset_card_of_nodup (show (bitsL n m).Nodup from List.nodup_range.filter _)]
  unfold sizeB
  congr 1
  ext x
  simp [bitsL]

theorem verified (d : Pack) (hh : d.header = true) (hc : d.Batch d.rows) :
    Verified d.n d.rows ∧ d.phi = d.n.totient := by
  simp only [Pack.header, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,hu⟩,hf⟩,hp⟩,hphi⟩,ht⟩,hnd⟩,hd⟩,hb⟩,hs⟩ := hh
  have : NeZero d.n := ⟨by omega⟩
  rw [← Nat.totient_eq_div_primeFactors_mul] at hphi
  have hr (r : Row) (h : r ∈ d.rows) :
      validB d.n r.mask = true ∧ r.size = sizeB d.n r.mask ∧
      joins d.n d.ps d.rows r = true ∧ massAt d.rows r = d.n.totient / r.size ∧
      (r.mass ≠ 0 → r.score = kernelScore d.n d.fs d.parity r.mask) ∧
      r.g = Kernel.genusB d.n r.mask r.size := by
    obtain ⟨g,t,hc⟩ := hc r h
    simp only [Pack.test, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bits_length, hphi] at hc
    obtain ⟨⟨⟨⟨⟨hv,hsize⟩,hj⟩,hm⟩,hscore⟩,hg⟩ := hc
    have hv' := validFast_sound hv
    refine ⟨hv',hsize,hj,hm,fun h => hscore.resolve_left h,?_⟩
    rw [hg,hsize,genus_eq hv',Kernel.genusB_eq hv']
  have hv : Verified d.n d.rows := by
    refine ⟨⟨hn,fun r h => (hr r h).1,fun r h => (hr r h).2.1,hd,hb,hs,
      d.ps,?_,fun r h => (hr r h).2.2.1⟩,hu,fun r h => (hr r h).2.2.2.2.2,
      fun r h => (hr r h).2.2.2.1,d.fs,d.parity,facB_sound hf,hnd,ht,
      fun r h => (hr r h).2.2.2.2.1⟩
    rw [← hphi]
    exact facB_sound hp
  exact ⟨hv,hphi⟩

theorem certify (d : Pack) (f : List ℕ) (hh : d.header = true) (hc : d.Batch d.rows)
    (he : indicesB d.phi d.rows = f) : Report d.n f := by
  obtain ⟨hv,hphi⟩ := verified d hh hc
  have : NeZero d.n := ⟨by have := hv.two; omega⟩
  rw [← he,hphi]
  exact hv.report

#print axioms certify

end Paper60.OggPort.Scan.Exact
