import Paper60.IndependentWork.GenusEnumeration.Result

/-! # Counts of signed subgroups of genus ≥ 2 at levels 201–400 (the table)

`countTable400.getD (N - 201) 0` is the number of signed subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ` with
`g(X_Δ(N)) ≥ 2`, certified level by level in `RMCount400a`–`RMCount400e` via
`GenusEnumeration.levelCheck` (certificate `checkB` of completeness of `enumL N`, as for
`13 ≤ N ≤ 200` in `GenusEnumeration.levelOK`). -/

namespace Paper60.RMCount400

open Paper60.IndependentWork.GenusEnumeration

/-- Counts for `N = 201, …, 400` (entry `N - 201`). -/
def countTable400 : List ℕ := [8, 6, 12, 14, 22, 4, 8, 30, 12, 16, 8, 6, 8, 2, 12, 15, 24, 8, 12, 16, 28, 9, 4, 22, 12, 8, 2, 15, 8, 6, 20, 16, 6, 18, 6, 4, 8, 10, 4, 54, 16, 4, 5, 12, 12, 8, 30, 20, 4, 6, 4, 30, 8, 6, 29, 7, 8, 8, 30, 30, 12, 4, 2, 32, 16, 20, 8, 8, 4, 9, 8, 29, 48, 6, 24, 10, 8, 4, 24, 54, 12, 4, 4, 8, 24, 12, 16, 22, 8, 16, 12, 12, 4, 8, 6, 24, 12, 4, 12, 16, 24, 6, 9, 24, 32, 10, 6, 20, 8, 12, 4, 54, 12, 8, 48, 8, 4, 6, 12, 29, 4, 8, 15, 8, 32, 5, 12, 22, 8, 16, 8, 4, 30, 2, 12, 54, 16, 8, 10, 29, 32, 20, 6, 20, 16, 4, 2, 16, 8, 12, 30, 22, 10, 4, 12, 8, 28, 2, 2, 54, 6, 12, 8, 48, 33, 12, 4, 16, 16, 24, 12, 20, 8, 10, 9, 10, 32, 20, 8, 24, 12, 4, 2, 17, 32, 12, 24, 12, 4, 30, 10, 20, 8, 6, 12, 20, 12, 6, 50, 30]

theorem countTable400_sum : countTable400.sum = 2948 := by decide +kernel

end Paper60.RMCount400
