import Paper60.SectionEight.ThirtyMiddleOrders
import Paper60.SectionEight.ThirtyQuarticClosure

/-! # Failure of descent requires six conjugate diamond groups

If the three conjugate deck involutions each determined just one group
of order four, the quartic generators would commute. Their normal closure
would have precisely the three free involutions as its nontrivial squares.
Two of the quartic subgroups would then give a free action of order 16.
-/

namespace Paper60.SectionEight.Thirty

open Group Subgroup TauCeti Paper60.Analytic ThirtyCovers

noncomputable section
attribute [local instance] finite_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private theorem commutative_closure {k : G} (hk : K = zpowers k) (ho : orderOf k = 4)
    (hc : centralizer {k ^ 2} = N) (hcore : k ∈ N.normalCore) :
    normalClosure {k} ≤ centralizer (normalClosure {k} : Set G) := by
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  rw [normalClosure, centralizer_closure]
  intro a ha
  obtain ⟨b,hb,h⟩ := mem_conjugatesOfSet_iff.mp ha
  rw [show b = k from hb] at h
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  let u := MulAut.conj g k
  change u * k = k * u
  by_cases he : u ^ 2 = k ^ 2
  · have hg : g ∈ N := by
      rw [← hc]
      apply mem_centralizer_singleton_iff.mpr
      unfold u at he
      rw [← map_pow, MulAut.conj_apply] at he
      exact mul_inv_eq_iff_eq_mul.mp he
    have hu : u ∈ K := ((mem_normalizer_iff.mp hg) _).mp (show k ∈ K by rw [hk]; exact mem_zpowers _)
    rw [hk] at hu
    obtain ⟨n, he⟩ := mem_zpowers_iff.mp hu
    exact (he ▸ (Commute.refl k).zpow_left n : Commute u k).eq
  have hn : u ∈ normalizer (zpowers k : Set G) := by
    rw [← hk]
    exact N.normalCore_le (Normal.conj_mem _ hcore g)
  exact (ThirtyFreePair.commute_of_distinct_squares
    (((MulAut.conj g).orderOf_eq _).trans ho) ho he hn (normalizes_conjugate hk g hcore)).eq

/-- At most three conjugates of the diamond group suffice for descent. -/
theorem central_of_three_diamonds (hi : N.index ≤ 3) : C = ⊤ := by
  by_contra hn
  obtain ⟨_,hc,hi'⟩ := descent_alternatives.resolve_left hn
  have heq : N = C := eq_of_index_dvd_index N_le_C (by
    have hl := index_antitone N_le_C
    exact (show N.index = C.index by omega).dvd)
  obtain ⟨t,w,hm,ht,hk,hj,hf,hw,_,_,hinv⟩ := witnesses
  let k := t ^ 2
  have ho : orderOf k = 4 := by unfold k; rw [orderOf_pow, ht]; decide
  have he : k ^ 2 = t ^ 4 := (pow_mul t 2 2).symm
  have hz : t ^ 4 ≠ 1 := by rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ht]; decide
  have hcen := centralizer_eq (show t ^ 4 ∈ J by rw [hj]; exact mem_zpowers _) hz
  have hcore : k ∈ N.normalCore := sq_core N hi (M_le_N hm)
  have hcomm := commutative_closure hk ho (by rw [he, hcen, heq]) hcore
  have hle : normalClosure {k} ≤ C := (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr hcore)).trans (N.normalCore_le.trans N_le_C)
  have hclass : (conjugatesOf (t ^ 4)).ncard = 3 := by
    rw [← index_centralizer_eq_ncard, hcen, hi']
  obtain ⟨g,hg⟩ : ∃ g : G, g ∉ C := by
    by_contra! h
    exact hn (top_unique (fun g _ => h g))
  let u := MulAut.conj g k
  have hu : orderOf u = 4 := ((MulAut.conj g).orderOf_eq _).trans ho
  have h₁ : k ∈ normalizer (zpowers u : Set G) := normalizes_conjugate hk g hcore
  have h₂ : u ∈ normalizer (zpowers k : Set G) := by
    rw [← hk]
    exact N.normalCore_le (Normal.conj_mem _ hcore g)
  have fz := hf _ (pow_mem (mem_zpowers _) 4) hz
  have fk : ∀ x : X, (k ^ 2) x ≠ x := he.symm ▸ fz
  have fu : ∀ x : X, (u ^ 2) x ≠ x := by
    unfold u
    rw [← map_pow]
    exact free_conjugate fk g
  apply ThirtyFreePair.no_pair (X := X) genus_field ho hu h₁ h₂ fk fu
  have hmem : k ∈ normalClosure {k} := subset_normalClosure (Set.mem_singleton _)
  rcases ThirtyQuarticClosure.squares C hc (M_le_C hm) (M_le_C hw) ht hinv hclass
      hle hcomm hmem (show u ∈ normalClosure {k} from Normal.conj_mem _ hmem g) with h | h
  · apply (hg _).elim
    rw [← hcen, ← he]
    apply mem_centralizer_singleton_iff.mpr
    have eq : (k ^ 2)⁻¹ = k ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← sq, ← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd
    unfold u at h
    rw [← map_pow, mul_eq_one_iff_inv_eq, eq, MulAut.conj_apply] at h
    exact mul_inv_eq_iff_eq_mul.mp h.symm
  · obtain ⟨a, ha⟩ := isConj_iff.mp h
    rw [← ha]
    exact free_conjugate fz a

/-- The noncentral case forces precisely two conjugate diamond groups
above each conjugate involution and exactly 16 liftable base automorphisms. -/
theorem six_conjugates (h : C ≠ ⊤) :
    N.index = 6 ∧ Nat.card N = 64 ∧ Nat.card fullDescent.range = 16 := by
  have hg := (failure_of_descent h).1
  have hd := sixty_four_dvd_normalizer (by rw [hg]; decide)
  have he := N.index_mul_card
  rw [hg] at he
  have hl := mt central_of_three_diamonds h
  have hle := Nat.mul_le_mul_right (Nat.card N) (show 4 ≤ N.index by omega)
  have hp := Nat.card_pos (α := N)
  have hc : Nat.card N = 64 := by omega
  rw [hc] at he
  have := card_N
  exact ⟨by omega, hc, by omega⟩

end
end Paper60.SectionEight.Thirty
