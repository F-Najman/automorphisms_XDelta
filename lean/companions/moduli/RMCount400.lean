import RMCount400a
import RMCount400b
import RMCount400c
import RMCount400d
import RMCount400e
import RMCount400f
import RMCount400g
import Paper60.IndependentWork.SmallGenus.Result

/-! # 4397 curves `X_Δ(N)` of genus at least 2 with `N ≤ 400`

Manuscript `main.tex` (fd7834f), line 796: "We test all these matrices for the 4397 curves X_Δ(N)
with N ≤ 400 and g_Δ ≥ 2 (see aut_orders.py), and in all cases the index agrees with Theorem 10.5 …
and every normalizing matrix σH has the form of Proposition 10.2."

This module proves the count: the number of pairs `(N, Δ)` with `1 ≤ N ≤ 400`, `-1 ∈ Δ ≤ (ℤ/N)ˣ`
and `g(X_Δ(N)) ≥ 2` is 4397 (`GenusEnumeration.genusTwoCount`, which counts subgroups, so curves
are counted by `(N, Δ)`). Levels `N ≤ 12` contribute nothing (`SmallGenus.result`), levels
`13 ≤ N ≤ 200` contribute 1449 (`GenusEnumeration.result`), and levels `201 ≤ N ≤ 400` contribute
2948, certified level by level (`RMCount400a`–`g`) with the same completeness certificate
(`checkB`, `checkB_complete`) and genus formula as `GenusEnumeration`. The other two assertions of
the sentence (the index agrees with Theorem 10.5, normalizing `σH` have the form of Proposition 10.2)
hold for every `N` by `card_BG_GammaDeltaR_hStar`, `relIndex_normG_eq_card_sigmaH'` and
`newman_delta'`, so no per-curve check is needed in Lean.
-/

namespace Paper60.RMCount400

open Paper60.IndependentWork.GenusEnumeration

theorem levelCheck400 : ∀ N, 201 ≤ N → N ≤ 400 →
    levelCheck N (enumL N) (countTable400.getD (N - 201) 0) = true := by
  intro N h1 h2
  interval_cases N
  exacts [lv201, lv202, lv203, lv204, lv205, lv206, lv207, lv208, lv209, lv210, lv211, lv212, lv213, lv214, lv215, lv216, lv217, lv218, lv219, lv220, lv221, lv222, lv223, lv224, lv225, lv226, lv227, lv228, lv229, lv230, lv231, lv232, lv233, lv234, lv235, lv236, lv237, lv238, lv239, lv240, lv241, lv242, lv243, lv244, lv245, lv246, lv247, lv248, lv249, lv250, lv251, lv252, lv253, lv254, lv255, lv256, lv257, lv258, lv259, lv260, lv261, lv262, lv263, lv264, lv265, lv266, lv267, lv268, lv269, lv270, lv271, lv272, lv273, lv274, lv275, lv276, lv277, lv278, lv279, lv280, lv281, lv282, lv283, lv284, lv285, lv286, lv287, lv288, lv289, lv290, lv291, lv292, lv293, lv294, lv295, lv296, lv297, lv298, lv299, lv300, lv301, lv302, lv303, lv304, lv305, lv306, lv307, lv308, lv309, lv310, lv311, lv312, lv313, lv314, lv315, lv316, lv317, lv318, lv319, lv320, lv321, lv322, lv323, lv324, lv325, lv326, lv327, lv328, lv329, lv330, lv331, lv332, lv333, lv334, lv335, lv336, lv337, lv338, lv339, lv340, lv341, lv342, lv343, lv344, lv345, lv346, lv347, lv348, lv349, lv350, lv351, lv352, lv353, lv354, lv355, lv356, lv357, lv358, lv359, lv360, lv361, lv362, lv363, lv364, lv365, lv366, lv367, lv368, lv369, lv370, lv371, lv372, lv373, lv374, lv375, lv376, lv377, lv378, lv379, lv380, lv381, lv382, lv383, lv384, lv385, lv386, lv387, lv388, lv389, lv390, lv391, lv392, lv393, lv394, lv395, lv396, lv397, lv398, lv399, lv400]

theorem genusTwoCount_eq_table {N : ℕ} (h1 : 201 ≤ N) (h2 : N ≤ 400) :
    genusTwoCount N = countTable400.getD (N - 201) 0 := by
  have hc := levelCheck400 N h1 h2
  simp only [levelCheck, Bool.and_eq_true, beq_iff_eq] at hc
  rw [genusTwoCount_eq_countB N (by omega) hc.1]
  exact hc.2

theorem countTable400_sum_Icc :
    ∑ N ∈ Finset.Icc 201 400, countTable400.getD (N - 201) 0 = 2948 := by
  decide +kernel

/-- **Levels `201 ≤ N ≤ 400`**: 2948 signed subgroups with `g ≥ 2`. -/
theorem result_201_400 : ∑ N ∈ Finset.Icc 201 400, genusTwoCount N = 2948 := by
  rw [← countTable400_sum_Icc]
  exact Finset.sum_congr rfl fun N hN => by
    have := Finset.mem_Icc.mp hN; exact genusTwoCount_eq_table this.1 this.2

/-- Levels `1 ≤ N ≤ 12` have no curve of genus `≥ 2`. -/
theorem genusTwoCount_small {N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ 12) : genusTwoCount N = 0 := by
  have : NeZero N := ⟨by omega⟩
  have : IsEmpty {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
      ∃ _ : (Paper60.gammaDelta N Δ).FiniteIndex, 2 ≤ Paper60.Analytic.genus (Paper60.gammaDelta N Δ)} :=
    ⟨fun ⟨Δ, _, _, hg⟩ =>
      absurd (le_trans hg (Paper60.IndependentWork.SmallGenus.result N h2 Δ)) (by norm_num)⟩
  exact Nat.card_of_isEmpty

/-- **4397 curves**: `∑_{N=1}^{400} #{Δ : -1 ∈ Δ ≤ (ℤ/N)ˣ, g(X_Δ(N)) ≥ 2} = 4397`. -/
theorem result_400 : ∑ N ∈ Finset.Icc 1 400, genusTwoCount N = 4397 := by
  have e1 : Finset.Icc 1 400 = Finset.Ioc 0 400 := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have e2 : Finset.Icc 1 12 = Finset.Ioc 0 12 := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have e3 : Finset.Icc 13 200 = Finset.Ioc 12 200 := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have e4 : Finset.Icc 201 400 = Finset.Ioc 200 400 := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hs : ∑ N ∈ Finset.Icc 1 12, genusTwoCount N = 0 :=
    Finset.sum_eq_zero fun N hN => by
      have := Finset.mem_Icc.mp hN; exact genusTwoCount_small this.1 this.2
  rw [e1, ← Finset.sum_Ioc_consecutive _ (by norm_num : 0 ≤ 200) (by norm_num : 200 ≤ 400),
    ← Finset.sum_Ioc_consecutive _ (by norm_num : 0 ≤ 12) (by norm_num : 12 ≤ 200),
    ← e2, ← e3, ← e4, hs, Paper60.IndependentWork.GenusEnumeration.result, result_201_400]

end Paper60.RMCount400

#print axioms Paper60.RMCount400.result_201_400
#print axioms Paper60.RMCount400.result_400
