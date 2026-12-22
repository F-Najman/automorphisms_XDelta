import PDVerified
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

def Report (n : ℕ) (indices : List ℕ) : Prop :=
  ∀ j, count n j = (indices.filter fun k => j == 0 || k == j).length

def failureB (phi : ℕ) (l : List Row) (r : Row) : Bool :=
  decide (2 ≤ phi / r.size ∧ -1 ≤ 2 * scoreAt l r - (r.g : ℤ))

def indicesB (phi : ℕ) (l : List Row) : List ℕ :=
  (l.filter (failureB phi l)).map fun r => phi / r.size

theorem count_eq (j : ℕ) :
    count N j = Nat.card {Δ : Subgroup (ZMod N)ˣ // Fails Δ ∧ (j = 0 ∨ Δ.index = j)} := by
  rw [count,dite_eq_right (NeZero.ne _)]

namespace Verified
open Census
variable {l : List Row} (c : Verified N l)
local notation "grp" => c.toCensus.group

theorem failure_iff (i : Index l) :
    Fails (grp i) ↔ failureB N.totient l i.val = true := by
  rw [Fails, c.perDelta_iff, c.toCensus.index, and_iff_right (c.toCensus.signed i),
    failureB,decide_eq_true_eq,not_lt]

include c in
theorem report : Report N (indicesB N.totient l) := by
  intro j
  let f := fun r : Row => (j == 0 || N.totient / r.size == j) && failureB N.totient l r
  let A := l.filter f
  have ha (r : Row) : r ∈ A ↔
      ∃ hr : r ∈ l, Fails (grp ⟨r, hr⟩) ∧ (j = 0 ∨ (grp ⟨r,hr⟩).index = j) := by
    simp only [A, List.mem_filter, f, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      c.failure_iff, c.toCensus.index]
    constructor
    · rintro ⟨hr,hj,hf⟩; exact ⟨hr,hf,hj⟩
    · rintro ⟨hr,hf,hj⟩; exact ⟨hr,hj,hf⟩
  have hn : A.Nodup := c.toCensus.unique_rows.filter _
  have hcard : Nat.card {e // e ∈ A} = A.length := by
    rw [← List.toFinset_card_of_nodup hn, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => List.mem_toFinset.symm)
  have he : (List.filter (fun k => j == 0 || k == j) (indicesB N.totient l)).length =
      A.length := by
    rw [indicesB,List.filter_map,List.length_map,List.filter_filter]
    rfl
  rw [he, ← hcard,count_eq]
  symm
  let toEntry := fun e : {r // r ∈ A} => (⟨e.val, List.mem_of_mem_filter e.property⟩ : Index l)
  let F : {r // r ∈ A} → {Δ : Subgroup (ZMod N)ˣ // Fails Δ ∧ (j = 0 ∨ Δ.index = j)} :=
    fun e => ⟨grp (toEntry e), ((ha e.val).mp e.property).choose_spec⟩
  refine Nat.card_eq_of_bijective F ⟨fun x y h => ?_, fun Δ => ?_⟩
  · exact Subtype.ext (congrArg (fun r : Index l => r.val) (c.toCensus.injective
      (show grp (toEntry x) = grp (toEntry y) from congrArg Subtype.val h)))
  · obtain ⟨i,hi⟩ := c.toCensus.complete Δ.val Δ.property.1.1
    have hm : i.val ∈ A := (ha _).mpr ⟨i.property, by rw [hi]; exact Δ.property⟩
    exact ⟨⟨i.val,hm⟩,Subtype.ext hi⟩

#print axioms report
end Verified

theorem report_nil (h : ∀ Δ : Subgroup (ZMod N)ˣ, -1 ∈ Δ → perDelta Δ) : Report N [] := by
  intro j
  rw [count_eq]
  have : IsEmpty {Δ : Subgroup (ZMod N)ˣ // Fails Δ ∧ (j = 0 ∨ Δ.index = j)} :=
    ⟨fun x => x.property.1.2.2 (h x.val x.property.1.1)⟩
  simp

theorem count_pos {Δ : Subgroup (ZMod N)ˣ} (h : Fails Δ)
    (j : ℕ) (hj : j = 0 ∨ Δ.index = j) : 0 < count N j := by
  rw [count_eq]
  have : Nonempty {Δ : Subgroup (ZMod N)ˣ // Fails Δ ∧ (j = 0 ∨ Δ.index = j)} :=
    ⟨Δ,h,hj⟩
  exact Nat.card_pos

theorem pass_of_zero {n : ℕ} (h : count n 0 = 0) : AllPass n := by
  intro _ Δ hs hΔ
  exact Classical.byContradiction fun h' => (count_pos (Δ := Δ) ⟨hs,hΔ,h'⟩ 0 (.inl rfl)).ne' h

end Paper60.OggPort.Scan.Exact
