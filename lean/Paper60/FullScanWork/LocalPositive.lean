import Paper60.FullScanTargets

/-! # LocalPositive: nonnegativity of the uncorrected local weighted sums

With `corr = false`, `localExact p t x y s false` is the (mixed) Möbius difference of
`F i j := [s ≤ (norms t i j).1] * ratio p t i j ≥ 0` in the step(s) along the prime ideals
above `p`, and `localWeighted` sums it against the weight `g m := max 0 (e+1-δ-m)`, where
`m = (norms t x y).2` is `x+y` (split), `2x` (inert) or `x` (ramified).
Abel summation (`abel1`) moves the differences onto `g`; the first difference of `g` is
nonnegative (decreasing weight) and, in the split case, the second difference of
`g` is nonnegative (convexity). Hence every term is nonnegative.

The argument holds for every splitting type, valuation `δ` and cutoff `s`; it does not
need the local type hypothesis or that `-D` is fundamental (`lw_nonneg`). -/

namespace Paper60.FullScanWork.LocalPositive

open Paper60.CMScanSpec Paper60.FullScanSpec Finset

/-- One-step backward difference with zero extension below `0`. -/
def D1 (F : ℕ → ℤ) (x : ℕ) : ℤ := F x - if 1 ≤ x then F (x-1) else 0

/-- Abel summation, general form. -/
theorem abel1_aux (g F : ℕ → ℤ) (N : ℕ) :
    ∑ x ∈ range N, g x * D1 F x =
      ∑ x ∈ range N, F x * (g x - g (x+1)) + (if N = 0 then 0 else F (N-1) * g N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    rcases N with _ | N
    · simp [D1]; ring
    · simp [D1]; ring

theorem abel1 (g F : ℕ → ℤ) (N : ℕ) (hg : g N = 0) :
    ∑ x ∈ range N, g x * D1 F x = ∑ x ∈ range N, F x * (g x - g (x+1)) := by
  rw [abel1_aux]; simp [hg]

/-- The weight `max 0 (e+1-δ-m)` as used in `localWeighted`. -/
def wt (e δ m : ℕ) : ℤ := if δ + m ≤ e then ((e-δ-m+1 : ℕ) : ℤ) else 0

theorem wt_zero (e δ m : ℕ) (h : e < m) : wt e δ m = 0 := by
  unfold wt; rw [ite_eq_right_iff.mpr]; intro; omega

theorem wt_anti (e δ m : ℕ) : wt e δ (m+1) ≤ wt e δ m := by
  unfold wt; split_ifs <;> omega

theorem wt_anti2 (e δ m : ℕ) : wt e δ (m+2) ≤ wt e δ m := by
  unfold wt; split_ifs <;> omega

theorem wt_convex (e δ m : ℕ) : 0 ≤ wt e δ m - 2 * wt e δ (m+1) + wt e δ (m+2) := by
  unfold wt; split_ifs <;> omega

/-- The nonnegative function whose Möbius differences `localExact` computes. -/
def Fv (p : ℕ) (t : Splitting) (s i j : ℕ) : ℤ :=
  if s ≤ (norms t i j).1 then (ratio p t i j : ℤ) else 0

theorem Fv_nonneg (p : ℕ) (t : Splitting) (s i j : ℕ) : 0 ≤ Fv p t s i j := by
  unfold Fv; split_ifs <;> simp

theorem exact_split (p x y s : ℕ) :
    localExact p .split x y s false =
      D1 (fun j => D1 (fun i => Fv p .split s i j) x) y := by
  unfold localExact
  simp only [ite_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rcases x with _ | x <;> rcases y with _ | y <;>
    simp [D1, Fv, mobiusSign] <;> split_ifs <;> ring

theorem exact_inert (p x s : ℕ) :
    localExact p .inert x 0 s false = D1 (fun i => Fv p .inert s i 0) x := by
  unfold localExact
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rcases x with _ | x <;> simp [D1, Fv, mobiusSign] <;> split_ifs <;> ring

theorem exact_ram (p x s : ℕ) :
    localExact p .ram x 0 s false = D1 (fun i => Fv p .ram s i 0) x := by
  unfold localExact
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rcases x with _ | x <;> simp [D1, Fv, mobiusSign] <;> split_ifs <;> ring

/-- `localWeighted` with the local data `(t, δ, s)` abstracted. -/
def LW (p e δ s : ℕ) (t : Splitting) : ℤ :=
  ∑ x ∈ Finset.range (e+1), ∑ y ∈ Finset.range (if t = .split then e+1 else 1),
    if δ + (norms t x y).2 ≤ e then
      ((e-δ-(norms t x y).2+1 : ℕ) : ℤ) * localExact p t x y s false else 0

theorem localWeighted_eq (p e D c : ℕ) :
    localWeighted p e D c false =
      LW p e (D.factorization p) (conductorCutoff p D c) (splitAt p D) := rfl

theorem LW_term (p e δ s : ℕ) (t : Splitting) (x y : ℕ) :
    (if δ + (norms t x y).2 ≤ e then
      ((e-δ-(norms t x y).2+1 : ℕ) : ℤ) * localExact p t x y s false else 0) =
      wt e δ (norms t x y).2 * localExact p t x y s false := by
  unfold wt; split_ifs <;> simp

theorem LW_nonneg (p e δ s : ℕ) (t : Splitting) : 0 ≤ LW p e δ s t := by
  unfold LW
  simp only [LW_term]
  cases t with
  | inert =>
    simp only [reduceCtorEq, ite_false, sum_range_one, norms, exact_inert]
    rw [abel1 (fun x => wt e δ (2*x)) _ _ (wt_zero _ _ _ (by omega))]
    refine sum_nonneg fun x _ => mul_nonneg (Fv_nonneg _ _ _ _ _) ?_
    have := wt_anti2 e δ (2*x)
    simp only [show 2*(x+1) = 2*x+2 by ring]; linarith
  | ram =>
    simp only [reduceCtorEq, ite_false, sum_range_one, norms, exact_ram]
    rw [abel1 (fun x => wt e δ x) _ _ (wt_zero _ _ _ (by omega))]
    refine sum_nonneg fun x _ => mul_nonneg (Fv_nonneg _ _ _ _ _) ?_
    have := wt_anti e δ x
    linarith
  | split =>
    simp only [ite_true, norms, exact_split]
    -- Abel summation in `y` for each fixed `x`.
    have h1 : ∀ x, ∑ y ∈ range (e+1), wt e δ (x+y) *
        D1 (fun j => D1 (fun i => Fv p .split s i j) x) y =
        ∑ y ∈ range (e+1), D1 (fun i => Fv p .split s i y) x *
          (wt e δ (x+y) - wt e δ (x+y+1)) := by
      intro x
      rw [abel1 (fun y => wt e δ (x+y)) _ _ (wt_zero _ _ _ (by omega))]
      rfl
    simp only [h1]
    rw [sum_comm]
    -- Abel summation in `x` for each fixed `y`.
    have h2 : ∀ y, ∑ x ∈ range (e+1), D1 (fun i => Fv p .split s i y) x *
        (wt e δ (x+y) - wt e δ (x+y+1)) =
        ∑ x ∈ range (e+1), Fv p .split s x y *
          ((wt e δ (x+y) - wt e δ (x+y+1)) - (wt e δ (x+1+y) - wt e δ (x+1+y+1))) := by
      intro y
      simp only [mul_comm (D1 _ _)]
      rw [abel1 (fun x => wt e δ (x+y) - wt e δ (x+y+1)) _ _
        (by rw [wt_zero _ _ _ (by omega), wt_zero _ _ _ (by omega)]; simp)]
    simp only [h2]
    refine sum_nonneg fun y _ => sum_nonneg fun x _ =>
      mul_nonneg (Fv_nonneg _ _ _ _ _) ?_
    have := wt_convex e δ (x+y)
    simp only [show x+1+y = x+y+1 by ring, show x+y+1+1 = x+y+2 by ring]
    linarith

/-- Nonnegativity for all data, without the type or discriminant hypotheses. -/
theorem lw_nonneg (p e D c : ℕ) : 0 ≤ localWeighted p e D c false := by
  rw [localWeighted_eq]; exact LW_nonneg _ _ _ _ _

/-- The frozen stage goal. -/
theorem result : Goal.LocalPositive := by
  intro n p D c _ _ _ _ _
  exact lw_nonneg _ _ _ _

end Paper60.FullScanWork.LocalPositive
