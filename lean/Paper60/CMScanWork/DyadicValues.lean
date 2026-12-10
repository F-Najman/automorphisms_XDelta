import Paper60.CMScanTargets

/-! # DyadicValues

The first six two-adic local factors
`Λ_2(1..6) = 4, 10, 20, 36, 66, 118`.

Each candidate `twoTerm e u k` has the exact shape `A + √8 · C` with natural
numbers `A` (the unramified part plus twice the `δ = 2` ramified sum) and `C`
(the larger of the two `δ = 3` twists by `±8`).  The pairs `(A, C)` for every
allowed type are computed by kernel evaluation (`decide`), and the maximum is
identified using the certified bounds `0 ≤ √8 ≤ 3`.

Candidate pairs `(A, C)`:
* `e = 1`: `(4,0)`
* `e = 2`: `(10,0) (4,0)`
* `e = 3`: `(20,0) (14,0) (2,1) (2,1)`
* `e = 4`: `(36,0) (34,0) (8,3) (8,3) (2,0) (2,0)`
* `e = 5`: `(64,0) (66,0) (22,7) (22,7) (8,0) (8,0) (2,0) (2,0)`
* `e = 6`: `(112,0) (118,0) (48,13) (48,13) (22,0) (22,0) (8,0) (8,0) (2,0) (2,0)`
-/

namespace Paper60.CMScanWork.DyadicValues

open Paper60.CMScanSpec

/-- Rational (natural) part of a dyadic candidate. -/
def twoA (e u k : ℕ) : ℕ :=
  unram 2 e (condTwo u k) +
    (if 2 ≤ e then 2 * localSum 2 e 2 .ram (condTwo ((u+1)%2) k) else 0)

/-- Coefficient of `√8` in a dyadic candidate. -/
def twoC (e u k : ℕ) : ℕ :=
  if 3 ≤ e then
    max (localSum 2 e 3 .ram (twistEight u k 0)) (localSum 2 e 3 .ram (twistEight u k 1))
  else 0

theorem twoTerm_eq (e u k : ℕ) :
    twoTerm e u k = (twoA e u k : ℝ) + Real.sqrt 8 * (twoC e u k : ℝ) := by
  unfold twoTerm twoA twoC
  split_ifs <;> push_cast <;> ring

theorem lam_two_eq (e : ℕ) :
    lam 2 e = ((((twoTypes e).map fun t => (twoA e t.1 t.2, twoC e t.1 t.2)).map
      fun p : ℕ × ℕ => (p.1 : ℝ) + Real.sqrt 8 * (p.2 : ℝ)).foldr max 0) := by
  unfold lam
  simp only [↓reduceIte, List.map_map, Function.comp_def, twoTerm_eq]

theorem le_foldr_max (l : List ℝ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

theorem foldr_max_le (l : List ℝ) (v : ℝ) (h0 : 0 ≤ v) (h : ∀ x ∈ l, x ≤ v) :
    l.foldr max 0 ≤ v := by
  induction l with
  | nil => simpa using h0
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem foldr_max_eq (l : List ℝ) (v : ℝ) (hv : v ∈ l) (h0 : 0 ≤ v)
    (h : ∀ x ∈ l, x ≤ v) : l.foldr max 0 = v :=
  le_antisymm (foldr_max_le l v h0 h) (le_foldr_max l v hv)

/-- Certified bound `√8 ≤ 3`. -/
theorem sqrt8_le_three : Real.sqrt 8 ≤ 3 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem pairs1 : (twoTypes 1).map (fun t => (twoA 1 t.1 t.2, twoC 1 t.1 t.2)) =
    [(4,0)] := by decide
theorem pairs2 : (twoTypes 2).map (fun t => (twoA 2 t.1 t.2, twoC 2 t.1 t.2)) =
    [(10,0), (4,0)] := by decide
theorem pairs3 : (twoTypes 3).map (fun t => (twoA 3 t.1 t.2, twoC 3 t.1 t.2)) =
    [(20,0), (14,0), (2,1), (2,1)] := by decide
theorem pairs4 : (twoTypes 4).map (fun t => (twoA 4 t.1 t.2, twoC 4 t.1 t.2)) =
    [(36,0), (34,0), (8,3), (8,3), (2,0), (2,0)] := by decide
theorem pairs5 : (twoTypes 5).map (fun t => (twoA 5 t.1 t.2, twoC 5 t.1 t.2)) =
    [(64,0), (66,0), (22,7), (22,7), (8,0), (8,0), (2,0), (2,0)] := by decide
theorem pairs6 : (twoTypes 6).map (fun t => (twoA 6 t.1 t.2, twoC 6 t.1 t.2)) =
    [(112,0), (118,0), (48,13), (48,13), (22,0), (22,0), (8,0), (8,0), (2,0), (2,0)] := by
  decide

theorem result : Paper60.CMScanSpec.Goal.DyadicValues := by
  have hs := sqrt8_le_three
  have hs0 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lam_two_eq, pairs1]
    apply foldr_max_eq <;> simp
  · rw [lam_two_eq, pairs2]
    apply foldr_max_eq <;> norm_num
  · rw [lam_two_eq, pairs3]
    apply foldr_max_eq <;> norm_num
    linarith
  · rw [lam_two_eq, pairs4]
    apply foldr_max_eq <;> norm_num
    linarith
  · rw [lam_two_eq, pairs5]
    apply foldr_max_eq <;> norm_num
    linarith
  · rw [lam_two_eq, pairs6]
    apply foldr_max_eq <;> norm_num
    linarith

end Paper60.CMScanWork.DyadicValues
