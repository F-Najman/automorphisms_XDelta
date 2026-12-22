import Paper60.IndependentWork.GenusEnumeration.Result

/-! # RMScanCount: the 1449 curves of §8 (r2, Paper 60 remaining mathematics)

Manuscript `main.tex` at `fd7834f`, line 574:
"For $N\leq 12$ all the curves $X_\Delta(N)$ have genus at most $1$. [...] There are $1449$ curves
$X_\Delta(N)$ of genus at least $2$ with $13\leq N\leq 200$".

`genusTwoCount N` counts **all** subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ` with `g(X_Δ(N)) ≥ 2`; the analytic genus
is that of `Γ_Δ(N)\ℍ*`. Completeness of the subgroup enumeration is `checkB_complete` in the library
(closure of the certified list under joins with cyclic subgroups). The count for `13 ≤ N ≤ 200` is the
library theorem `GenusEnumeration.result`; here we add the levels `N ≤ 12`.
-/

namespace Paper60.RMScan
open Paper60.IndependentWork.GenusEnumeration

/-- At level `1` the only signed subgroup gives `X(1)`, of genus `0`. -/
theorem genusTwoCount_one : genusTwoCount 1 = 0 := by
  unfold genusTwoCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨Δ, hneg, _, hg⟩ => ?_⟩
  have H := twelve_mul_genus_gammaDelta 1 Δ hneg
  have hΔ : Δ.index = 1 := Subgroup.index_eq_one.mpr (Subsingleton.elim _ _)
  have hG : (CongruenceSubgroup.Gamma0 1).index = 1 := by
    rw [index_Gamma0_eq_psiB]; decide
  rw [hΔ, hG] at H
  have hs : 1 ≤ ∑ g : (1 : ℕ).divisors, (Δ.map (labelHom g)).index := by
    have h1 : (1 : ℕ) ∈ (1 : ℕ).divisors := by decide
    calc 1 ≤ (Δ.map (labelHom (⟨1, h1⟩ : (1 : ℕ).divisors))).index :=
          Nat.one_le_iff_ne_zero.mpr (Subgroup.index_ne_zero_of_finite)
      _ ≤ _ := Finset.single_le_sum (f := fun g : (1 : ℕ).divisors => (Δ.map (labelHom g)).index)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

private def smallLevelOK (N : ℕ) : Bool := checkB N (enumL N) && countB N == 0

private theorem smallLevelOK_all : (List.range' 2 11).all smallLevelOK = true := by decide +kernel

/-- **No curve of genus `≥ 2` at levels `1 ≤ N ≤ 12`** (main.tex l. 574). -/
theorem genusTwoCount_le12 {N : ℕ} (h1 : 1 ≤ N) (h : N ≤ 12) : genusTwoCount N = 0 := by
  rcases Nat.lt_or_ge N 2 with h0 | h2
  · obtain rfl : N = 1 := by omega
    exact genusTwoCount_one
  · have hl : smallLevelOK N = true :=
      List.all_eq_true.mp smallLevelOK_all N (List.mem_range'_1.mpr ⟨h2, by omega⟩)
    simp only [smallLevelOK, Bool.and_eq_true, beq_iff_eq] at hl
    rw [genusTwoCount_eq_countB N h2 hl.1, hl.2]

theorem sum_le12 : ∑ N ∈ Finset.Icc 1 12, genusTwoCount N = 0 :=
  Finset.sum_eq_zero fun N hN => genusTwoCount_le12 (Finset.mem_Icc.mp hN).1 (Finset.mem_Icc.mp hN).2

/-- **The 1449 curves** (main.tex l. 574): over all levels `1 ≤ N ≤ 200` there are exactly `1449`
signed subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ` with `g(X_Δ(N)) ≥ 2`, all of them at levels `13 ≤ N ≤ 200`. -/
theorem count_1449 :
    ∑ N ∈ Finset.Icc 1 200, genusTwoCount N = 1449 ∧
    ∑ N ∈ Finset.Icc 13 200, genusTwoCount N = 1449 ∧
    ∀ N, 1 ≤ N → N ≤ 12 → genusTwoCount N = 0 := by
  refine ⟨?_, result, fun N h1 h2 => genusTwoCount_le12 h1 h2⟩
  have hsplit : Finset.Icc 1 200 = Finset.Icc 1 12 ∪ Finset.Icc 13 200 := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_Icc] at hx hy; omega), sum_le12, result]

#print axioms genusTwoCount_one
#print axioms genusTwoCount_le12
#print axioms count_1449

end Paper60.RMScan
