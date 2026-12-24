import RMScanPositive

/-! # RMSec7Levels: the level lists and numerical assertions of §7 (r2)

Manuscript `main.tex` at `fd7834f`.

* Prop. 6.9 (`prop:exact`, l. 488–499): "The assumption of Lemma 6.4 holds for all $N>200$ except for the
  $3$ square-free values $N\in\{213,285,429\}$ and the following $55$ values: 207, 216, …, 6912."
  → `exactLevels_printed` (the library's `Levels.exactLevels` is exactly the printed 3 + 55 levels).
* Prop. 7.1 (`prop:scans`, l. 519–531), a), b), c) → `prop71a`, `prop71b`, `prop71c`, `prop71b_levels`,
  `prop71c_levels`.
* Lemma 7.2 (`lem:gonality`, l. 535–543) and its proof (l. 545–547, "$N\leq\psi(N)\leq 1600\cdot 12/7<2743$")
  → `lemma72a`, `lemma72b`, `lemma72b_count`, `lemma72c`, `lemma72c_210`, `lemma72_2743`.
* Remark after the proof of Theorem 1.1 for N > 200 (l. 560–570): six exceptions and 19 levels
  → `remark_six`, `remark_19`.

Most of the arithmetic is the library's `Paper60.Levels`. This module quotes it against the printed text
and adds the 2743 step and the printed lists.
-/

set_option autoImplicit false

namespace Paper60.RMSec7
open Paper60.Levels Paper60.RMScan Paper60.OggPort

/-! ### The smallest prime not dividing `N` -/

/-- `leastMissingPrime N` is "the smallest prime $\ell\nmid N$" of Lemma 7.2 and Prop. 7.1. -/
theorem leastMissingPrime_is_smallest {N : ℕ} (hN : N ≠ 0) :
    (leastMissingPrime N).Prime ∧ ¬ leastMissingPrime N ∣ N ∧
      ∀ p, p.Prime → p < leastMissingPrime N → p ∣ N :=
  ⟨(leastMissingPrime_spec hN).1, (leastMissingPrime_spec hN).2,
    fun _ hp hlt => dvd_of_prime_lt_leastMissingPrime hN hp hlt⟩

/-! ### Lemma 7.2 -/

/-- Lemma 7.2 a): "If $\ell\geq 13$, then $7\psi(N)>1600(\ell+1)$." (paper's statement) -/
theorem lemma72a {N : ℕ} (hN : N ≠ 0) (h : 13 ≤ leastMissingPrime N) :
    1600 * (leastMissingPrime N + 1) < 7 * psi N := lemma7_2a hN h

/-- Lemma 7.2 b), first sentence: "If $N>500$, then $7\psi(N)>800(\ell+1)$, and $7\psi(N)>1600(\ell+1)$
unless $N\leq 840$." (paper's statement) -/
theorem lemma72b {N : ℕ} (hN : 500 < N) :
    800 * (leastMissingPrime N + 1) < 7 * psi N ∧
      (840 < N → 1600 * (leastMissingPrime N + 1) < 7 * psi N) := lemma7_2b hN

/-- Lemma 7.2 b), second sentence: "There are $105$ values $N>500$ with $7\psi(N)\leq 1600(\ell+1)$."
(paper's statement: the set of such `N` is the explicit list `Levels.exceptionalLevels`, of length 105, Nodup) -/
theorem lemma72b_count :
    (∀ N, N ∈ Levels.exceptionalLevels ↔ 500 < N ∧ 7 * psi N ≤ 1600 * (leastMissingPrime N + 1)) ∧
      Levels.exceptionalLevels.length = 105 ∧ Levels.exceptionalLevels.Nodup :=
  ⟨Levels.mem_exceptionalLevels_iff, Levels.exceptionalLevels_count, Levels.exceptionalLevels_nodup⟩

/-- Lemma 7.2 c): "If $200<N\leq 500$ and $N\neq 210$, then $7\psi(N)>400(\ell+1)$." (paper's statement) -/
theorem lemma72c {N : ℕ} (hlo : 200 < N) (hhi : N ≤ 500) (hne : N ≠ 210) :
    400 * (leastMissingPrime N + 1) < 7 * psi N := lemma7_2c hlo hhi hne

/-- The exclusion of `210` in c) is necessary (not stated in the paper, which only excludes it). -/
theorem lemma72c_210 : 7 * psi 210 ≤ 400 * (leastMissingPrime 210 + 1) := level210_exception

/-- The proof step of Lemma 7.2 (l. 547): "If $\ell\leq 11$, then a failure of one of the inequalities in
b) or c) implies $N\leq\psi(N)\leq 1600\cdot 12/7<2743$". Stated for the weakest of the three
inequalities' failure, `7ψ(N) ≤ 1600(ℓ+1)` (failures of the 800 and 400 versions imply it). -/
theorem lemma72_2743 {N : ℕ} (hN : N ≠ 0) (hl : leastMissingPrime N ≤ 11)
    (hf : 7 * psi N ≤ 1600 * (leastMissingPrime N + 1)) : N ≤ psi N ∧ psi N < 2743 := by
  have := le_psi hN
  exact ⟨this, by omega⟩

/-! ### Proposition 6.9 list -/

/-- The printed list of Prop. 6.9: three square-free values and 55 further values. -/
def prop69Squarefree : List ℕ := [213, 285, 429]
def prop69Printed55 : List ℕ :=
  [207, 216, 225, 240, 243, 252, 256, 279, 288, 300, 320, 324, 336, 351,
   360, 363, 375, 378, 384, 392, 400, 432, 441, 480, 486, 504, 512, 540,
   567, 576, 600, 640, 648, 675, 720, 756, 768, 784, 800, 864, 900, 972,
   1024, 1080, 1152, 1296, 1440, 1536, 1728, 2304, 2592, 3072, 3456, 4608, 6912]

theorem exactLevels_printed :
    prop69Printed55.length = 55 ∧ prop69Printed55.Nodup ∧
    (prop69Squarefree.all fun n => decide (Squarefree n)) = true ∧
    (prop69Printed55.all fun n => decide (¬ Squarefree n)) = true ∧
    (∀ n, n ∈ exactLevels ↔ n ∈ prop69Squarefree ∨ n ∈ prop69Printed55) ∧
    exactLevels.length = 58 ∧ (exactLevels.all fun n => decide (200 < n)) = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, fun n => ?_, by decide,
    by decide⟩
  have h1 : (exactLevels.all fun n => decide (n ∈ prop69Squarefree ∨ n ∈ prop69Printed55)) = true := by
    decide
  have h2 : ((prop69Squarefree ++ prop69Printed55).all fun n => decide (n ∈ exactLevels)) = true := by
    decide
  constructor
  · intro h; exact of_decide_eq_true (List.all_eq_true.mp h1 n h)
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp h2 n (List.mem_append.mpr h))

/-! ### Proposition 7.1 -/

/-- The printed list of Prop. 7.1 b) (l. 524–527). -/
def prop71bPrinted : List ℕ :=
  [216, 225, 256, 288, 320, 384, 432, 512, 576, 648, 675,
   768, 864, 1024, 1152, 1296, 1536, 1728, 2304, 2592, 3456, 4608]

/-- "$N$ is one of the $22$ levels …": the library's `indexFourLevels` is the printed list, and all its
levels belong to the 55 levels of Prop. 6.9. -/
theorem prop71b_levels :
    indexFourLevels = prop71bPrinted ∧ prop71bPrinted.length = 22 ∧ prop71bPrinted.Nodup ∧
    (prop71bPrinted.all fun n => decide (n ∈ prop69Printed55)) = true := by
  refine ⟨rfl, by decide, by decide, by decide⟩

/-- Prop. 7.1 c), the level list: "$N>500$ is not one of the levels in b), either $N$ is one of the
levels of Prop. 6.9 or $7\psi(N)\leq 1600(\ell+1)$ […]. There are $113$ such levels, the largest being
$6912$." (paper's statement) -/
theorem prop71c_levels :
    (∀ N, N ∈ scanX0Levels ↔ 500 < N ∧ N ∉ prop71bPrinted ∧
      (N ∈ exactLevels ∨ 7 * psi N ≤ 1600 * (leastMissingPrime N + 1))) ∧
    scanX0Levels.length = 113 ∧ scanX0Levels.Nodup ∧ scanX0Levels.max? = some 6912 :=
  ⟨mem_scanX0Levels_iff, scanX0Levels_count, scanX0Levels_nodup, scanX0Levels_max⟩

/-- Prop. 7.1 a). Paper: "In each of the following cases, the scan shows that $X_\Delta(N)$ satisfies one
of the conditions of Prop. 4.1: a) $200<N\leq 500$ and $i_\Delta\leq 3$, or $200<N\leq 500$ is
square-free and $\Delta$ is arbitrary." STRONGER VARIANT of the conclusion (no hypothesis on `i_Δ` or
square-freeness), proved by the library's `Scan.proposition71`, not by the scan. -/
theorem prop71a {N : ℕ} [NeZero N] (hlo : 200 < N) (_hhi : N ≤ 500) (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (_h : Δ.index ≤ 3 ∨ Squarefree N) : Prop41 N Δ :=
  prop41_of_passesFull (Scan.proposition71 Δ hs hlo)

/-- Prop. 7.1 b): "$N$ is one of the $22$ levels […] and $i_\Delta\leq 4$." Same STRONGER VARIANT. -/
theorem prop71b {N : ℕ} [NeZero N] (hN : N ∈ prop71bPrinted) (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (_h : Δ.index ≤ 4) : Prop41 N Δ := by
  have : 200 < N := by
    have := List.all_eq_true.mp (show (prop71bPrinted.all fun n => decide (200 < n)) = true by decide) N hN
    exact of_decide_eq_true this
  exact prop41_of_passesFull (Scan.proposition71 Δ hs this)

/-- Prop. 7.1 c): "[…] and $\Delta=(\mathbb Z/N\mathbb Z)^\times$." The library's `Scan.proposition71c`
gives the (CM) inequality and a gonality-or-trace alternative at these 113 levels; we state the paper's
conclusion. -/
theorem prop71c {N : ℕ} [NeZero N] (hN : N ∈ scanX0Levels) :
    Prop41 N (⊤ : Subgroup (ZMod N)ˣ) := by
  have : 200 < N := by have := ((mem_scanX0Levels_iff N).mp hN).1; omega
  exact prop41_of_passesFull (Scan.proposition71 ⊤ (Subgroup.mem_top _) this)

/-! ### Remark after the proof for N > 200 -/

/-- l. 563–570: "Of the $113$ levels in part c), the right-hand side exceeds $2(\ell+1)$ at all but $510$,
$540$, $570$, $600$, $630$ and $840$." (paper's statement, with $\max\{7/800,(\ell-1)/(12(\ell^2+1))\}$
cleared of denominators in `combinedGonalityBound`) -/
theorem remark_six :
    scanX0Levels.filter (fun n => decide (¬ combinedGonalityBound n)) =
      [510, 540, 570, 600, 630, 840] := combinedGonalityBound_exceptions

/-- "Retaining these six levels and those in part c) that occur in Prop. 6.9 leaves $19$ levels to scan." -/
theorem remark_19 :
    (scanX0Levels.filter (fun n => decide (¬ combinedGonalityBound n ∨ n ∈ exactLevels))).length = 19 :=
  reducedScan_count

#print axioms leastMissingPrime_is_smallest
#print axioms lemma72a
#print axioms lemma72b
#print axioms lemma72b_count
#print axioms lemma72c
#print axioms lemma72c_210
#print axioms lemma72_2743
#print axioms exactLevels_printed
#print axioms prop71b_levels
#print axioms prop71c_levels
#print axioms prop71a
#print axioms prop71b
#print axioms prop71c
#print axioms remark_six
#print axioms remark_19

end Paper60.RMSec7
