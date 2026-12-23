import Paper60.SectionEight.ThirtyLifts

/-! # Descent at odd modular index on X₁(30)

At index nine the only remaining nontrivial orbit of the upper deck
involution has size three. Parity then forces a Sylow 2-subgroup to fix
the whole orbit. Sylow conjugacy inside a centralizer reduces the orbit
to the one already seen under the Sylow normalizer.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti Paper60.Analytic ThirtyCovers

private theorem fixed_by_fusion {A : Type*} [Group A] [Finite A]
    (P : Sylow 2 A) (z : A) (hn : normalizer (P : Set A) ≤ centralizer {z})
    (hp : P.toSubgroup ≤ (centralizer {z}).normalCore) :
    centralizer {z} = ⊤ := by
  apply top_unique
  intro g _
  have hx : z ∈ centralizer P := by
    intro u hu
    exact (mem_centralizer_singleton_iff.mp ((centralizer {z}).normalCore_le (hp hu))).eq
  have hy : g⁻¹ * z * g ∈ centralizer P := by
    intro u hu
    have h := (mem_centralizer_singleton_iff.mp
      ((centralizer {z}).normalCore_le (Normal.conj_mem u (hp hu) g))).eq
    calc
      u * (g⁻¹ * z * g) = g⁻¹ * ((g * u * g⁻¹) * z) * g := by group
      _ = g⁻¹ * z * g * u := by rw [h]; group
  obtain ⟨n, hn', he⟩ := P.conj_eq_normalizer_conj_of_mem_centralizer z g hx hy
  have hh := (mem_centralizer_singleton_iff.mp (hn hn')).eq
  have hv : g⁻¹ * z * g = z := he.trans (by rw [mul_assoc, ← hh, inv_mul_cancel_left])
  apply mem_centralizer_singleton_iff.mpr
  calc
    g * z = g * (g⁻¹ * z * g) := by rw [hv]
    _ = z * g := by group

noncomputable section
attribute [local instance] finite_aut finite_field_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem central_of_index_nine (hi : M.index = 9) : C = ⊤ := by
  have hd := index_dvd_of_le M_le_C
  rw [hi] at hd
  have hl := C.index_pos
  have hu := Nat.le_of_dvd (by decide : 0 < 9) hd
  have h9 := smaller_class_of_index_nine hi
  have hc : C.index = 1 ∨ C.index = 3 := by
    interval_cases C.index <;> first | decide | contradiction
  rcases hc with h1 | h3
  · exact index_eq_one.mp h1
  obtain ⟨t, _, _, ht, _, hj, _⟩ := witnesses
  have hz : t ^ 4 ≠ 1 := by rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ht]; decide
  have hcen := centralizer_eq (show t ^ 4 ∈ J by rw [hj]; exact mem_zpowers _) hz
  let P := (IsPGroup.of_card (p := 2) (n := 5) card_M).toSylow (by rw [hi]; decide)
  rw [← hcen]
  apply fixed_by_fusion P
  · rw [hcen]
    exact normalizer_le.trans N_le_C
  rw [hcen]
  have hg : Nat.card G = 288 := by rw [← M.index_mul_card, hi, card_M]
  intro u hu
  exact ThirtyCosets.mem_three_core C h3 u ((M.orderOf_dvd_natCard hu).trans card_M.dvd)
    (fun f => ThirtyParity.sign_trivial genus_field (.inr hg) f u)

/-- At odd modular index all automorphisms descend to the genus-five curve. -/
theorem central_of_odd_index (h : Odd M.index) : C = ⊤ := by
  have hi := M.index_mul_card
  rw [card_M] at hi
  have hp := possible_orders
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rw [Nat.odd_iff] at h
  rcases (show M.index ≤ 3 ∨ M.index = 5 ∨ M.index = 9 by omega) with h3 | h5 | h9
  · exact central_of_index_le_three h3
  · exact central_of_index_five h5
  · exact central_of_index_nine h9

theorem descent_or_large_normalizer : C = ⊤ ∨ 64 ∣ Nat.card N := by
  by_cases h : Odd M.index
  · exact .inl (central_of_odd_index h)
  right
  apply sixty_four_dvd_normalizer
  rw [← M.index_mul_card, card_M]
  rw [Nat.odd_iff] at h
  omega

end
end Paper60.SectionEight.Thirty
