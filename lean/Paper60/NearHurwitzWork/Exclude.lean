import Paper60.NearHurwitzWork.Gap

/-! # Excluding a group order by a fixed point

Let `X` be a compact Riemann surface of genus `g`, with `n = #Aut(ℂ(X)/ℂ)` and `K = 2g - 2`.
Riemann–Hurwitz for `X → X/Aut` (`PlaceStab.exists_branch_data`) together with a finite check
(`mem_of_branch`) puts every ramification index `> 1` in a list `S`.

* `card_ne_of_fixed`: an automorphism `u` of order `> 1` with a fixed point forces
  `orderOf u ∣ e` for the ramification index `e > 1` of that point
  (`PlaceStab.dvd_ramificationIdx_of_fixed`); if `orderOf u` divides no element of `S`, the order
  `n` is impossible.
* `card_ne_of_nil`: if the finite check has no solutions at all (`S = []`), the order `n` is
  impossible. -/

namespace Paper60.NearHurwitzWork

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- The branch indices of the full automorphism group, from a finite check. -/
theorem branch_mem [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    {n K : ℕ} (S D : List ℕ)
    (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n →
      a ∈ S ∧ b ∈ S ∧ c ∈ S)
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (hcard : Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) = n)
    (hgenus : 2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 = K) :
    ∃ e : Multiset ℕ, e ≠ 0 ∧ (∀ x ∈ e, x ∈ S) ∧
      ∀ P : Place ℂ (MeromorphicFunction X),
        1 < Place.ramificationIdx (IntermediateField.fixedField
          (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) P →
        Place.ramificationIdx (IntermediateField.fixedField
          (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) P ∈ e := by
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X) ⊤
  have hc : Nat.card (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)) = n := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
  rw [hc] at he hkey
  rw [hgenus] at hkey
  obtain ⟨-, hne, hS⟩ := mem_of_branch S D hD htri he hn hK0 hK hkey
  exact ⟨e, hne, hS, hmem⟩

/-- **A fixed point excludes the order `n`.** -/
theorem card_ne_of_fixed [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    {n K : ℕ} (S D : List ℕ)
    (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n →
      a ∈ S ∧ b ∈ S ∧ c ∈ S)
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (hgenus : 2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 = K)
    (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (x : X) (hx : u x = x) (hu : 1 < orderOf u)
    (hS : ∀ s ∈ S, ¬ orderOf u ∣ s) :
    Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) ≠ n := by
  intro hcard
  obtain ⟨e, -, heS, hmem⟩ := branch_mem S D hD htri hn hK0 hK hcard hgenus
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed u x hx
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField
        (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) (place x) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have hle := Nat.le_of_dvd hpos hd
  exact hS _ (heS _ (hmem _ (lt_of_lt_of_le hu hle))) hd

/-- **An order without admissible branch data is impossible.** -/
theorem card_ne_of_nil [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    {n K : ℕ} (D : List ℕ)
    (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n → False)
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (hgenus : 2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 = K) :
    Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) ≠ n := by
  intro hcard
  obtain ⟨e, hne, heS, -⟩ := branch_mem (K := K) [] D hD
    (fun a ha b hb c hc h ↦ (htri a ha b hb c hc h).elim) hn hK0 hK hcard hgenus
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  simpa using heS x hx

end Paper60.NearHurwitzWork
