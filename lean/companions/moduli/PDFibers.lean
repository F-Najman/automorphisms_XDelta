import CheckScanPerDelta

/-! # Counting the CM terms with a given character kernel

A signed subgroup is contained in the kernels of as many characters
as its index. Descending induction therefore recovers the number with
each exact kernel. Adapted from CheckEightFibers. The partition works over any additive
commutative monoid, in particular the integers used for the excess.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Paper60.OggPort.Scan.Exact
open SectionSeven CMBridgeWork.DimensionBridge
open scoped Classical

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]
  (H : ι → Subgroup (ZMod N)ˣ) (hi : Function.Injective H)
  (hs : ∀ i, (-1 : (ZMod N)ˣ) ∈ H i)
  (hall : ∀ K : Subgroup (ZMod N)ˣ, -1 ∈ K → ∃ i, H i = K)

private noncomputable def fiber (j : ι) : Finset ((ZMod N)ˣ →* ℂˣ) :=
  Finset.univ.filter fun χ => χ.ker = H j

include hi hs hall in
private theorem sum_fibers {A : Type} [AddCommMonoid A] (i : ι) (f : ((ZMod N)ˣ →* ℂˣ) → A) :
    ∑ χ : deltaCharacters (H i), f χ.val =
      ∑ j, if H i ≤ H j then ∑ χ ∈ fiber H j, f χ else 0 := by
  let s := Finset.univ.filter fun χ : (ZMod N)ˣ →* ℂˣ => H i ≤ χ.ker
  have he (χ : (ZMod N)ˣ →* ℂˣ) : χ ∈ s ↔ χ ∈ deltaCharacters (H i) := by
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h x hx => h hx, fun h x hx => h x hx⟩
  rw [← Finset.sum_subtype s he f]
  calc
    _ = ∑ χ ∈ s, ∑ j, if χ.ker = H j then f χ else 0 := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      obtain ⟨j, hj⟩ := hall χ.ker ((Finset.mem_filter.mp hχ).2 (hs i))
      simp only [← hj, hi.eq_iff, Fintype.sum_ite_eq]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : H i ≤ H j
      · rw [ite_eq_left h, ← Finset.sum_filter]
        apply Finset.sum_congr _ fun _ _ => rfl
        ext χ
        simp only [fiber, s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun hh => ⟨hh.symm ▸ h, hh⟩⟩
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro χ hχ
        exact ite_eq_right fun (hh : χ.ker = H j) => h (hh ▸ (Finset.mem_filter.mp hχ).2)

include hi hs hall in
private theorem card_fiber (w : ι → ℕ)
    (hw : ∀ i, (∑ j, if H i ≤ H j then w j else 0) = (H i).index)
    (i : ι) : (fiber H i).card = w i := by
  have hc (j : ι) : Fintype.card (deltaCharacters (H j)) = (H j).index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ (H j)
  suffices ∀ K : Subgroup (ZMod N)ˣ, ∀ j, H j = K → (fiber H j).card = w j from
    this (H i) i rfl
  intro K
  induction K using WellFoundedGT.induction with
  | ind K ih =>
    rintro j rfl
    have e : (∑ k, if H j ≤ H k then (fiber H k).card else 0) =
        ∑ k, if H j ≤ H k then w k else 0 := by
      rw [hw, ← hc]
      simpa using (sum_fibers H hi hs hall j (fun _ => (1 : ℕ))).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => if H j ≤ H k then w k else 0) (Finset.mem_univ j),
      ite_eq_left le_rfl, ite_eq_left le_rfl] at e
    have er : (∑ k ∈ Finset.univ.erase j, if H j ≤ H k then (fiber H k).card else 0) =
        ∑ k ∈ Finset.univ.erase j, if H j ≤ H k then w k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      split
      · rename_i h
        exact ih (H k) (lt_of_le_of_ne h fun eq => (Finset.mem_erase.mp hk).1 (hi eq.symm)) k rfl
      · rfl
    rw [er] at e
    exact Nat.add_right_cancel e

include hi hs hall in

theorem integer_sum (w : ι → ℕ) (b : ι → ℤ) (f : ((ZMod N)ˣ →* ℂˣ) → ℤ)
    (hw : ∀ i, (∑ j, if H i ≤ H j then w j else 0) = (H i).index)
    (hb : ∀ j, w j ≠ 0 → ∀ χ : (ZMod N)ˣ →* ℂˣ, χ.ker = H j → f χ = b j)
    (i : ι) : (∑ χ : deltaCharacters (H i), f χ.val) =
      ∑ j, if H i ≤ H j then (w j : ℤ) * b j else 0 := by
  rw [sum_fibers H hi hs hall i f]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [← card_fiber H hi hs hall w hw j, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun χ hχ => hb j ?_ χ (Finset.mem_filter.mp hχ).2
    rw [← card_fiber H hi hs hall w hw j]
    exact (Finset.card_pos.mpr ⟨χ,hχ⟩).ne'
  · rfl

#print axioms integer_sum

end Paper60.OggPort.Scan.Exact
