import Paper60.IndependentWork.GenusEnumeration.Result

/-! # Counting proper signed subgroups without any genus computation

The input format and the completeness proof are the ones used for the small levels.
For the larger levels, check a few rows of the join table at a time.
-/

namespace Paper60.LargeSubgroups
open Paper60.IndependentWork.GenusEnumeration

variable {N : ℕ} {L A B : List (ℕ × ℕ)}

def rows (n : ℕ) (l a : List (ℕ × ℕ)) : Bool :=
  a.all (fun e => validB n e.1 && e.2 == sizeB n e.1) &&
  a.all (fun e => (unitsL n).all (fun x => e.1.testBit x || joinOK n l e.1 e.2 x))

theorem append (ha : rows N L A = true) (hb : rows N L B = true) :
    rows N L (A ++ B) = true := by
  simp only [rows, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩

def header (n : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide l.Nodup && l.any (fun e => e.1 == baseMask n) &&
  (List.range n).all (fun x => !(baseMask n).testBit x || x == 1 || x == n - 1)

theorem check (ha : header N L = true) (hb : rows N L L = true) : checkB N L = true := by
  simp only [rows, header, checkB, Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨hb.1, ha.1.1⟩, ha.1.2⟩, ha.2⟩, hb.2⟩

variable [NeZero N]

abbrev Signed (n : ℕ) [NeZero n] :=
  {Δ : Subgroup (ZMod n)ˣ // (-1 : (ZMod n)ˣ) ∈ Δ}

noncomputable def properCount (n : ℕ) [NeZero n] :=
  Nat.card {Δ : Signed n // Δ.val ≠ ⊤}

theorem signed_eq (hc : checkB N L = true) (hN : 2 ≤ N) : Nat.card (Signed N) = L.length := by
  have hcard : Nat.card {e // e ∈ L} = L.length := by
    rw [← List.toFinset_card_of_nodup (checkB_nodup hc), ← Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => List.mem_toFinset.symm)
  rw [← hcard]
  symm
  let F : {e // e ∈ L} → Signed N := fun e =>
    ⟨maskSub e.1.1 (checkB_valid hc e.2), neg_one_mem_maskSub _⟩
  refine Nat.card_eq_of_bijective F ⟨fun e e' hee => ?_, fun Δ => ?_⟩
  · have h1 := maskSub_injective _ _ (congrArg Subtype.val hee)
    have h2 : e.1.2 = e'.1.2 := by rw [checkB_size hc e.2, checkB_size hc e'.2, h1]
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨e, he, hv, heq⟩ := checkB_complete hc hN Δ.1 Δ.2
    exact ⟨⟨e, he⟩, Subtype.ext heq⟩

theorem proper_eq (hc : checkB N L = true) (hN : 2 ≤ N) :
    properCount N = L.length - 1 := by
  classical
  let t : Signed N := ⟨⊤, Subgroup.mem_top _⟩
  have hf : (fun Δ : Signed N => Δ.val ≠ ⊤) = (fun Δ => Δ ≠ t) := by
    funext Δ
    change (Δ.val ≠ t.val) = (Δ ≠ t)
    simp only [Ne, Subtype.ext_iff]
  rw [properCount, hf, ← signed_eq hc hN]
  let := Fintype.ofFinite (Signed N)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

end Paper60.LargeSubgroups
