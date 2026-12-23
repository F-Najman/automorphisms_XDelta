import Paper60.AutomorphismLiftingWork.PlaceStab

/-! A sharp bound for the full automorphism group from one fixed point.

Removing the contribution of the marked branch point from the orbifold
deficit leaves at least two other contributions in genus zero. The first
possible sum above one is 1/2 + 2/3. This gives equality for (2,3,m).
-/

namespace Paper60.FullLevel
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

private def weight (n : ℕ) : ℚ := 1 - 1 / (n : ℚ)

private theorem half_le {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ weight n := by
  have hc : (2 : ℚ) ≤ n := by exact_mod_cast hn
  unfold weight
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hc]

private theorem two_thirds_le {n : ℕ} (hn : 3 ≤ n) : 2 / 3 ≤ weight n := by
  have hc : (3 : ℚ) ≤ n := by exact_mod_cast hn
  unfold weight
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) hc]

private theorem weight_lt_one {n : ℕ} (hn : 2 ≤ n) : weight n < 1 := by
  unfold weight
  exact sub_lt_self _ (by positivity)

private theorem weight_gap (s : Multiset ℕ) (hs : ∀ a ∈ s, 2 ≤ a)
    (h : 1 < (s.map weight).sum) : 7 / 6 ≤ (s.map weight).sum := by
  rcases Multiset.exists_mem_of_ne_zero (show s ≠ 0 by intro he; norm_num [he] at h) with ⟨a, ha⟩
  have ha2 := hs a ha
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  simp only [Multiset.map_cons, Multiset.sum_cons] at h ⊢
  have ht : t ≠ 0 := by
    intro he
    simp [he] at h
    linarith [weight_lt_one ha2]
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ht
  have hb2 := hs b (Multiset.mem_cons_of_mem hb)
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [Multiset.map_cons, Multiset.sum_cons] at h ⊢
  have hu : ∀ n ∈ u, 2 ≤ n := fun n hn =>
    hs n (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hn))
  have hnonneg (v : Multiset ℕ) (hv : ∀ n ∈ v, 2 ≤ n) : 0 ≤ (v.map weight).sum := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
    linarith [half_le (hv n hn)]
  by_cases he : u = 0
  · rw [he, Multiset.map_zero, Multiset.sum_zero, add_zero] at h ⊢
    rcases (show 3 ≤ a ∨ 3 ≤ b ∨ (a = 2 ∧ b = 2) by omega) with ha3 | hb3 | ⟨rfl, rfl⟩
    · linarith [two_thirds_le ha3, half_le hb2]
    · linarith [half_le ha2, two_thirds_le hb3]
    · norm_num [weight] at h
  · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero he
    have hc2 := hu c hc
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [Multiset.map_cons, Multiset.sum_cons]
    linarith [half_le ha2, half_le hb2, half_le hc2,
      hnonneg v (fun n hn => hu n (Multiset.mem_cons_of_mem hn))]

/-- A branch of index at least m forces deficit at least 1/6 − 1/m. -/
theorem deficit_bound (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n)
    (hpos : 0 < 2 * (γ : ℚ) - 2 + (e.map fun n : ℕ => 1 - 1 / (n : ℚ)).sum)
    {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) (hd : d ∈ e) :
    1 / 6 - 1 / (m : ℚ) ≤ 2 * (γ : ℚ) - 2 + (e.map fun n : ℕ => 1 - 1 / (n : ℚ)).sum := by
  have hd2 := he d hd
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hd
  change 0 < 2 * (γ : ℚ) - 2 + ((d ::ₘ s).map weight).sum at hpos
  change _ ≤ 2 * (γ : ℚ) - 2 + ((d ::ₘ s).map weight).sum
  rw [Multiset.map_cons, Multiset.sum_cons] at hpos ⊢
  have hs : ∀ n ∈ s, 2 ≤ n := fun n hn => he n (Multiset.mem_cons_of_mem hn)
  have hw : 1 - 1 / (m : ℚ) ≤ weight d := sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmd : (m : ℚ) ≤ d)) _
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · push_cast at hpos ⊢
    have h := weight_gap s hs (by linarith [weight_lt_one hd2])
    linarith
  · have hγ' : (1 : ℚ) ≤ γ := by exact_mod_cast hγ
    have hsum : 0 ≤ (s.map weight).sum := by
      apply Multiset.sum_nonneg
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
      linarith [half_le (hs n hn)]
    linarith

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- An automorphism of order m fixing a point bounds the entire group.
The bound is sharp for the principal modular curves of level m ≥ 7. -/
theorem fixed_point_bound [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    (hg : 2 ≤ genus ℂ (MeromorphicFunction X))
    (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (x : X) (hx : u x = x) (hu : 1 < orderOf u) :
    (Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) : ℚ) *
      (1 / 6 - 1 / (orderOf u : ℚ)) ≤ 2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 := by
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X) ⊤
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv] at hkey
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed u x hx
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField
        (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) (place x) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have hle := Nat.le_of_dvd hpos hd
  have he' := hmem _ (hu.trans_le hle)
  have hg' : (2 : ℚ) ≤ genus ℂ (MeromorphicFunction X) := by exact_mod_cast hg
  rw [← hkey]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply deficit_bound γ e (fun n hn => (he n hn).1) _ (by omega) hle he'
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)))
  rw [hkey]
  linarith

end Paper60.FullLevel
