import Paper60.SectionEight.Thirty320
import Paper60.SectionEight.ThirtyFreePair

/-! # Descent for a diamond normalizer of order 64 and index at most three

Every conjugate of the order-four diamond lies in the normal core.
Their squares belong to the modular group. Moving such a square by
the order-eight generator would give a free action of order sixteen.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti Paper60.Analytic ThirtyCovers

noncomputable section
attribute [local instance] finite_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private theorem square_in_M {L : Subgroup G} (hl : M ≤ L) (hc : Nat.card L = 64)
    {u : G} (hu : u ∈ L) : u ^ 2 ∈ M := by
  have hi : (M.subgroupOf L).index = 2 := by
    have hh := (M.subgroupOf L).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hl).toEquiv, card_M, hc] at hh
    omega
  exact sq_mem_of_index_two hi (⟨u,hu⟩ : L)

private theorem free_conjugate {a : G} (ha : ∀ x : X, a x ≠ x) (g : G) :
    ∀ x : X, MulAut.conj g a x ≠ x := by
  intro x hx
  apply ha (g⁻¹ x)
  apply g.injective
  change (g * a * g⁻¹) x = _
  rw [show (g * a * g⁻¹) x = x from hx, Diffeomorph.inv_apply]
  exact (g.apply_symm_apply x).symm

private theorem normalizes_conjugate {k : G} (hk : K = zpowers k) (g : G)
    {a : G} (ha : a ∈ N.normalCore) : a ∈ normalizer (zpowers (MulAut.conj g k) : Set G) := by
  change a ∈ normalizer (zpowers ((MulAut.conj g).toMonoidHom k) : Set G)
  rw [← MonoidHom.map_zpowers, ← hk, ← map_equiv_normalizer_eq]
  exact ⟨(MulAut.conj g).symm a, N.normalCore_le
    (by simpa using Normal.conj_mem a ha g⁻¹), (MulAut.conj g).apply_symm_apply _⟩

private theorem fixes_conjugate (hc : Nat.card C = 64)
    {t : G} (hm : t ∈ M) (ht : orderOf t = 8) (hk : K = zpowers (t ^ 2))
    (hf : ∀ x : X, (t ^ 4) x ≠ x) (hcore : t ^ 2 ∈ N.normalCore) (g : G) :
    Commute t (MulAut.conj g (t ^ 4)) := by
  let u := MulAut.conj g (t ^ 2)
  let v := MulAut.conj t u
  have hu : orderOf u = 4 := ((MulAut.conj g).orderOf_eq _).trans (by rw [orderOf_pow, ht]; decide)
  have hv : orderOf v = 4 := ((MulAut.conj t).orderOf_eq _).trans hu
  have he : u ^ 2 = MulAut.conj g (t ^ 4) := by rw [show 4 = 2 * 2 by decide, pow_mul, map_pow]
  have hu' : u ∈ N.normalCore := Normal.conj_mem _ hcore g
  have hv' : v ∈ N.normalCore := Normal.conj_mem _ hu' t
  have h₁ : v ∈ normalizer (zpowers u : Set G) := normalizes_conjugate hk g hv'
  have h₂ : u ∈ normalizer (zpowers v : Set G) := by
    have heq : v = MulAut.conj (t * g) (t ^ 2) := by rw [map_mul]; rfl
    rw [heq]
    exact normalizes_conjugate hk _ hu'
  have fu : ∀ x : X, (u ^ 2) x ≠ x := by rw [he]; exact free_conjugate hf _
  have fv : ∀ x : X, (v ^ 2) x ≠ x := by
    unfold v
    rw [← map_pow]
    exact free_conjugate fu _
  rw [← he]
  have hm' := square_in_M M_le_C hc (N_le_C (N.normalCore_le hu'))
  have hp : v ^ 2 * u ^ 2 ∈ K := by
    have h := K.mul_mem (square_deck hm) (square_deck (M.mul_mem (M.inv_mem hm) hm'))
    unfold v
    rw [← map_pow, MulAut.conj_apply]
    convert h using 1
    rw [sq (t⁻¹ * u ^ 2)]
    group
  by_contra hn
  have hne : v ^ 2 * u ^ 2 ≠ 1 := by
    intro heq
    have h₂ : (u ^ 2)⁻¹ = u ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← sq, ← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hu.dvd
    unfold v at heq
    rw [← map_pow, MulAut.conj_apply, mul_eq_one_iff_eq_inv, h₂] at heq
    exact hn (mul_inv_eq_iff_eq_mul.mp heq)
  exact ThirtyFreePair.no_pair (X := X) genus_field hv hu h₁ h₂ fv fu
    (DiamondDeck.free _ DiamondCovers.cover_30.2 hp hne)

/-- All automorphisms descend if the centralizer has order 64 and the
diamond group has at most three conjugates. -/
theorem central_of_small_normalizer (hc : Nat.card C = 64) (hi : N.index ≤ 3) : C = ⊤ := by
  obtain ⟨t, _, hm, ht, hk, hj, hf, _⟩ := witnesses
  have hz : t ^ 4 ≠ 1 := by rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ht]; decide
  have he := centralizer_eq (show t ^ 4 ∈ J by rw [hj]; exact mem_zpowers _) hz
  have hcore := sq_core N hi (M_le_N hm)
  have hfix := fixes_conjugate hc hm ht hk (hf _ (pow_mem (mem_zpowers _) _) hz) hcore
  apply top_unique
  intro g _
  have hmem : MulAut.conj g t ∈ C := by
    rw [← he]
    apply mem_centralizer_singleton_iff.mpr
    have hh := (hfix g⁻¹).map (MulAut.conj g)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at hh
    exact hh
  apply normalizes_generator hj
  rw [map_pow]
  apply mem_upper
  · rw [show 4 = 2 * 2 by decide, pow_mul]
    exact square_deck (square_in_M M_le_C hc hmem)
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, (MulAut.conj g).orderOf_eq, ht]

/-- Fourth powers in any overgroup of order 64 containing the modular
subgroup belong to the upper deck group. In particular its normalizer
centralizes the upper deck involution. -/
theorem normalizer_64_le_C {L : Subgroup G} (hl : M ≤ L) (hc : Nat.card L = 64) :
    normalizer (L : Set G) ≤ C := by
  obtain ⟨t, _, hm, ht, _, hj, _⟩ := witnesses
  intro g hg
  have hmem : MulAut.conj g t ∈ L := ((mem_normalizer_iff.mp hg) _).mp (hl hm)
  apply normalizes_generator hj
  rw [map_pow]
  apply mem_upper
  · rw [show 4 = 2 * 2 by decide, pow_mul]
    exact square_deck (square_in_M hl hc hmem)
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, (MulAut.conj g).orderOf_eq, ht]

theorem dvd_128_centralizer (h : 128 ∣ Nat.card G) : 128 ∣ Nat.card C := by
  obtain ⟨L,hL,hl⟩ := Sylow.exists_subgroup_card_pow_succ (p := 2) (n := 5)
    ((by decide : 64 ∣ 128).trans h) card_M
  exact (Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 6) h hL).trans
    (card_dvd_of_le (normalizer_64_le_C hl hL))

theorem central_of_192 (h : Nat.card G = 192) : C = ⊤ := by
  have hn := sixty_four_dvd_normalizer (by rw [h]; decide)
  have hc := hn.trans (card_dvd_of_le N_le_C)
  have he := N.index_mul_card
  have he' := C.index_mul_card
  rw [h] at he he'
  have hin : N.index ≤ 3 := by
    have := Nat.mul_le_mul_left N.index (Nat.le_of_dvd Nat.card_pos hn)
    omega
  have hd := index_dvd_of_le N_le_C
  have hu := index_antitone N_le_C
  have hp := C.index_pos
  rcases (show C.index = 1 ∨ C.index = 2 ∨ C.index = 3 by omega) with h1 | h2 | h3
  · exact index_eq_one.mp h1
  · rw [h2] at he'
    omega
  · rw [h3] at he'
    exact central_of_small_normalizer (by omega) hin

/-- Only one of the seven candidate orders still permits failure of descent. -/
theorem descent_alternatives :
    C = ⊤ ∨ (Nat.card G = 384 ∧ Nat.card C = 128 ∧ C.index = 3) := by
  have hp := remaining_orders
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have hi := M.index_mul_card
  rw [card_M] at hi
  rcases hp with h | h | h | h | h | h | h
  · exact .inl (central_of_index_le_three (by omega))
  · exact .inl (central_of_index_le_three (by omega))
  · exact .inl (central_of_index_le_three (by omega))
  · have hd := dvd_128_centralizer h.symm.dvd
    have hh := Nat.le_of_dvd Nat.card_pos hd
    exact .inl (eq_of_le_of_card_ge le_top (by rw [card_top,h]; exact hh))
  · exact .inl (central_of_192 h)
  · exact .inl (central_of_320 h)
  have hd := dvd_128_centralizer (by rw [h]; decide)
  have he := C.index_mul_card
  rw [h] at he
  have hi' := Nat.mul_le_mul_left C.index (Nat.le_of_dvd Nat.card_pos hd)
  have hp := C.index_pos
  rcases (show C.index = 1 ∨ C.index = 2 ∨ C.index = 3 by omega) with h1 | h2 | h3
  · exact .inl (index_eq_one.mp h1)
  · rw [h2] at he
    omega
  · rw [h3] at he
    exact .inr ⟨h,by omega,h3⟩

end
end Paper60.SectionEight.Thirty
