import Paper60.NearHurwitzWork.Exclude
import Paper60.X0Batch.Starter

/-! # A reusable list of candidate orders from the genus and the modular count

For the compact curve `X` of a finite-index subgroup `Γ ≤ SL₂(ℤ)` of genus `g ≥ 2` with `m`
modular automorphisms, the order `n = #Aut(X)` satisfies

* `m ∣ n` (the modular automorphisms form a subgroup);
* `n = 84 (g − 1)` or `n ≤ 48 (g − 1)` (the Hurwitz gap, `HurwitzGap`);
* if `n > 12 (g − 1)` and `n` is even, then `n/a + n/b + n/c + 2g − 2 = n` for some divisors
  `a, b, c ≥ 2` of `n` (Riemann–Hurwitz for `X → X/Aut(X)`, `NearHurwitzWork.card_ne_of_nil`).

`card_aut_mem_candidates` packages this as `n ∈ candidates g m`, a list that the kernel computes
for given `g` and `m`. The tables in `TgapTable` evaluate it for ordinary curves `X₀(N)` and for
Table 1 curves. These are lists of possible orders, not full orders. -/

namespace Paper60.OpusFour.Tgap

open TauCeti TauCeti.RiemannSurface MeromorphicFunction NearHurwitzWork
open scoped MatrixGroups

/-- An admissible triangle signature `(0; a, b, c)` for a group of order `n` on a curve with
`2g − 2 = K`. The third index is determined by the first two: `n / c = n − K − n/a − n/b`. -/
def HasTriple (n K : ℕ) : Prop :=
  ∃ a ∈ n.divisors, ∃ b ∈ n.divisors, 2 ≤ a ∧ 2 ≤ b ∧
    0 < n - K - n / a - n / b ∧ (n - K - n / a - n / b) ∣ n ∧ 2 ≤ n / (n - K - n / a - n / b) ∧
    n / a + n / b + (n - K - n / a - n / b) + K = n

instance (n K : ℕ) : Decidable (HasTriple n K) := by
  unfold HasTriple
  infer_instance

/-- The candidate orders for genus `g` and modular count `m`. -/
def candidates (g m : ℕ) : List ℕ :=
  (List.range (84 * (g - 1) + 1)).filter fun n ↦
    decide (0 < n ∧ m ∣ n ∧ (n = 84 * (g - 1) ∨ n ≤ 48 * (g - 1)) ∧
      (n ≤ 12 * (g - 1) ∨ ¬ 2 ∣ n ∨ HasTriple n (2 * g - 2)))

/-- The orders allowed by divisibility and Hurwitz's bound alone. -/
def naive (g m : ℕ) : List ℕ :=
  (List.range (84 * (g - 1) + 1)).filter fun n ↦ decide (0 < n ∧ m ∣ n)

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

local instance : CompactSpace (Analytic.Curve Γ) :=
  Γ.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType (Analytic.Curve Γ) :=
  Γ.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- **The candidate list.** -/
theorem card_aut_mem_candidates {g m : ℕ} (hg : Analytic.genus Γ = g) (h2 : 2 ≤ g)
    (hm : Nat.card {u : Analytic.Aut Γ // Analytic.IsModular u} = m) :
    Nat.card (Analytic.Aut Γ) ∈ candidates g m := by
  let X := Analytic.Curve Γ
  have hk : TauCeti.genus ℂ (MeromorphicFunction X) = g :=
    MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
      ((analyticGenus_eq_genus (X := X)).trans hg)
  have : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
    finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
      isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [hk]; exact h2)
  have hcard : Nat.card (Analytic.Aut Γ) =
      Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
    Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))
  have : Finite (Analytic.Aut Γ) :=
    Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective
  have gap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := MeromorphicFunction X)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed (by rw [hk]; exact h2)
  rw [← hcard, hk] at gap
  have hdvd : m ∣ Nat.card (Analytic.Aut Γ) := by
    rw [← hm]
    exact (Analytic.modularAutSubgroup Γ).card_subgroup_dvd_card
  have hpos : 0 < Nat.card (Analytic.Aut Γ) := Nat.card_pos
  have hle : Nat.card (Analytic.Aut Γ) ≤ 84 * (g - 1) := by omega
  have htri : Nat.card (Analytic.Aut Γ) ≤ 12 * (g - 1) ∨ ¬ 2 ∣ Nat.card (Analytic.Aut Γ) ∨
      HasTriple (Nat.card (Analytic.Aut Γ)) (2 * g - 2) := by
    by_contra hc
    simp only [not_or, not_le, not_not] at hc
    obtain ⟨hbig, hev, hno⟩ := hc
    set n := Nat.card (Analytic.Aut Γ) with hn
    refine card_ne_of_nil (X := X) (n := n) (K := 2 * g - 2)
      ((n.divisors.filter (2 ≤ ·)).toList)
      (fun x hx hxn ↦ by simp [hx, hxn, Nat.pos_iff_ne_zero.mp hpos])
      (fun a ha b hb c hc h ↦ hno ?_) hev (by omega) (by omega) ?_ hcard.symm
    · simp only [Finset.mem_toList, Finset.mem_filter, Nat.mem_divisors] at ha hb hc
      have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
      have hr : n - (2 * g - 2) - n / a - n / b = n / c := by
        generalize n / a = x at h ⊢
        generalize n / b = y at h ⊢
        generalize n / c = z at h ⊢
        omega
      have hc0 : 0 < n / c := Nat.div_pos (Nat.le_of_dvd hpos hc.1.1) (by omega)
      refine ⟨a, Nat.mem_divisors.mpr ha.1, b, Nat.mem_divisors.mpr hb.1, ha.2, hb.2, ?_, ?_, ?_, ?_⟩
      · rw [hr]; exact hc0
      · rw [hr]; exact Nat.div_dvd_of_dvd hc.1.1
      · rw [hr, Nat.div_div_self hc.1.1 hn0]; exact hc.2
      · rw [hr]; exact h
    · rw [hk, Nat.cast_sub (by omega : 2 ≤ 2 * g)]
      push_cast
      ring
  simp only [candidates, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hpos, hdvd, gap, htri⟩

end Paper60.OpusFour.Tgap

#print axioms Paper60.OpusFour.Tgap.card_aut_mem_candidates
