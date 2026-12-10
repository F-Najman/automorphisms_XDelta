import Paper60.FullScanTargets
import Paper60.CMScanWork.WholeClass
import Paper60.FullScanWork.ClassBound69
import Paper60.FullScanWork.LocalPositive
import Paper60.FullScanWork.UnitParity

/-! # ScoreSound: the integer score dominates the displayed paper expression

Conventions compared (paper `B(χ)` vs. `review_cm_exact_integer.c`):

* **Class numbers.** The paper uses the field class number `h(-D)`, here
  `#primitiveReducedForms D` (TauCeti, equal to `classNumber K` for any imaginary quadratic `K`
  of discriminant `-D`). The code uses `classBound D`: the bucket count for `D ≤ 10^7` (equal to
  `h`, `ClassFast`) and the analytic Lemma 6.5 bound above `10^7` (only an upper bound).
  `prim_le_classBound` proves `h(-D) ≤ classBound D` for *every* fundamental `-D`, with no
  size restriction (`WholeClass` + `classNumber_eq_card_primitiveReducedForms_of_discr_eq`).
* **Signed unit correction.** The code subtracts, for `D > 4`, the product of the
  `corr = true` local factors (the `Ehat(…,1)` term, removing the contribution of `±1`). The
  paper's displayed `B` has no such term. Under an even selection this product is `0`
  (`UnitParity.result`: the corrected product is nonzero only when the total local parity
  equals that of the odd character `χ_{-D}`), so for even selections the two conventions
  differ only through the class-number factor. No sign assumption is made: the proof uses the
  vanishing, not a sign.
* **Positivity.** Each uncorrected local factor `localWeighted … false` is `≥ 0`
  (`LocalPositive.lw_nonneg`, hypothesis-free), hence so is the product, and replacing
  `h(-D)` by the larger `classBound D` can only increase each term.
* `D ∈ {3, 4}` (extra units) carry no correction in either convention.

`result : Goal.ScoreSound`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. -/

namespace Paper60.FullScanWork.ScoreSound

open TauCeti Paper60.CMScanSpec Paper60.FullScanSpec

/-- Field class number (as primitive reduced forms) never exceeds the checker's `classBound`,
for every positive `D` with `-D` fundamental (including `D > 10^7`). -/
theorem prim_le_classBound (D : ℕ) (hD0 : 0 < D) (hf : Int.IsFundamentalDiscr (-(D:ℤ))) :
    (primitiveReducedForms D).card ≤ classBound D := by
  obtain ⟨n, _, hdisc⟩ := ClassBound69.exists_field D hf
  obtain ⟨hK, hTC⟩ := ClassBound69.kn_facts n
  have hW := (CMScanWork.WholeClass.result.{0} (ClassBound69.Kn n) hK D hD0 hdisc).1
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdisc] at hW
  exact hW

/-- The uncorrected local product is nonnegative. -/
theorem prod_nonneg (n D : ℕ) (c : ℕ → ℕ) :
    0 ≤ ∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) false :=
  Finset.prod_nonneg fun _ _ => LocalPositive.lw_nonneg _ _ _ _

/-- Under an even selection the code's score has no correction term. -/
theorem score_eq (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℕ) (hc : evenSelection n c) :
    score n c = ∑ D ∈ n.divisors.filter (fun D : ℕ => Int.IsFundamentalDiscr (-(D:ℤ))),
      (classBound D : ℤ) * ∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) false := by
  classical
  unfold score
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hD
  split_ifs with h4
  · rw [UnitParity.result n D hn hD.1.1 h4 hD.2 c hc, sub_zero]
  · rw [sub_zero]

theorem result : Goal.ScoreSound := by
  intro n hn c hc
  classical
  rw [score_eq n hn c hc]
  unfold paperScore
  refine Finset.sum_le_sum fun D hD => ?_
  have hD' := hD
  rw [Finset.mem_filter, Nat.mem_divisors] at hD'
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD'.1.1 (by omega)
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg n D c)
  exact_mod_cast prim_le_classBound D hD0 hD'.2

end Paper60.FullScanWork.ScoreSound
