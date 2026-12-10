import Paper60.FullScanTargets
import Paper60.FullScanWork.Disc69

/-! Discriminant coverage for positive levels, including both even families. -/

namespace Paper60.FullScanWork.DiscCoverage
open Paper60.FullScanSpec

/-- Right-hand side of the frozen statement. -/
def RHS (n D : ℕ) : Prop := ∃ d : ℕ, d ∣ n ∧ Odd d ∧ Squarefree d ∧
    ((D=d ∧ d%4=3) ∨ (D=4*d ∧ d%4=1 ∧ 4 ∣ n) ∨ (D=8*d ∧ 8 ∣ n))

/-- The intended statement (hypothesis `0 < n` outside the biconditional). -/
theorem intended (n D : ℕ) (hn : 0 < n) :
    (D ∣ n ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D) ↔ RHS n D :=
  Disc69.dvd_fund_iff n D hn

/-- For each fixed positive `n`, the frozen biconditional holds. -/
theorem frozen_of_pos (n D : ℕ) (hn : 0 < n) :
    (0 < n → (D ∣ n ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D)) ↔ RHS n D := by
  rw [← intended n D hn]
  exact ⟨fun h => h hn, fun h _ => h⟩

/-- At `n = 0` the right-hand side reduces to fundamentality of `-D`. -/
theorem rhs_zero (D : ℕ) : RHS 0 D ↔ Int.IsFundamentalDiscr (-(D:ℤ)) := by
  rw [Disc69.fund_iff]
  constructor
  · rintro ⟨d, -, hodd, hsq, hD⟩
    exact ⟨d, hodd, hsq, by
      rcases hD with h | ⟨h1, h2, -⟩ | ⟨h1, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h1)⟩
  · rintro ⟨d, hodd, hsq, hD⟩
    exact ⟨d, dvd_zero d, hodd, hsq, by
      rcases hD with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1, h.2, dvd_zero 4⟩)
      · exact Or.inr (Or.inr ⟨h, dvd_zero 8⟩)⟩

/-- Exact description of the failing instances of the frozen biconditional. -/
theorem counterexample_iff (n D : ℕ) :
    ¬ ((0 < n → (D ∣ n ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D)) ↔ RHS n D) ↔
      (n = 0 ∧ ¬ Int.IsFundamentalDiscr (-(D:ℤ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rhs_zero]
    have : (0 < 0 → (D ∣ 0 ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D)) := fun h => absurd h (lt_irrefl 0)
    rw [iff_true_left this, and_iff_right rfl]
  · simp only [frozen_of_pos n D hn, not_true_eq_false, false_iff, not_and]
    intro h; omega

/-- `(n, D) = (0, 0)` is the smallest counterexample, since both components are `0`. -/
theorem smallest_counterexample :
    ¬ ((0 < 0 → ((0:ℕ) ∣ 0 ∧ Int.IsFundamentalDiscr (-((0:ℕ):ℤ)) ∧ (0:ℕ) < 0)) ↔ RHS 0 0) := by
  intro h
  obtain ⟨d, -, hodd, -, hD⟩ := h.mp (fun h0 => absurd h0 (lt_irrefl 0))
  have := hodd.pos
  omega

theorem result : Goal.DiscCoverage := intended

end Paper60.FullScanWork.DiscCoverage
