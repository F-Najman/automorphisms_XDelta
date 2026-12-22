import PDCheck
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

open Census

noncomputable def proper (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    Nat.card {Δ : Subgroup (ZMod n)ˣ // (-1 : (ZMod n)ˣ) ∈ Δ ∧ 2 ≤ Δ.index}

theorem Census.proper_eq {l : List Row} (c : Census N l) : proper N = l.length - 1 := by
  let S := {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ}
  let t : S := ⟨⊤, Subgroup.mem_top _⟩
  let e : Index l → S := fun i => ⟨c.group i, c.signed i⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j h => c.injective (congrArg Subtype.val h),fun Δ => ?_⟩
    obtain ⟨i,hi⟩ := c.complete Δ.val Δ.property
    exact ⟨i,Subtype.ext hi⟩
  have hs : Nat.card S = l.length := by
    rw [← Nat.card_eq_of_bijective e he]
    conv_rhs => rw [← List.toFinset_card_of_nodup c.unique_rows, ← Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun r => List.mem_toFinset.symm)
  have hc : Nat.card {Δ : S // Δ ≠ t} = l.length - 1 := by
    let := Fintype.ofFinite S
    rw [← hs, Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    simp
  rw [proper,dite_eq_right (NeZero.ne _),← hc]
  let F : {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧ 2 ≤ Δ.index} → {Δ : S // Δ ≠ t} :=
    fun Δ => ⟨⟨Δ.val,Δ.property.1⟩,by
      intro ht
      have hh := Subgroup.index_eq_one.mpr (show Δ.val = ⊤ from congrArg Subtype.val ht)
      have := Δ.property.2
      omega⟩
  apply Nat.card_eq_of_bijective F
  refine ⟨fun i j h => Subtype.ext (congrArg (fun z : {Δ : S // Δ ≠ t} => z.val.val) h),
    fun Δ => ?_⟩
  have h1 : Δ.val.val.index ≠ 1 :=
    fun h => Δ.property (Subtype.ext (Subgroup.index_eq_one.mp h))
  have h0 := Δ.val.val.index_ne_zero_of_finite
  exact ⟨⟨Δ.val.val,Δ.val.property, by omega⟩,rfl⟩

theorem certify_size (d : Pack) (r : ℕ) (hh : d.header = true) (hc : d.Batch d.rows)
    (hl : d.rows.length - 1 = r) : proper d.n = r := by
  have hv := (verified d hh hc).1
  have : NeZero d.n := ⟨by have := hv.two; omega⟩
  exact (Census.proper_eq hv.toCensus).trans hl

#print axioms certify_size

end Paper60.OggPort.Scan.Exact
