import Paper60.CMScanWork.FirstTheta
import Paper60.CMScanWork.RatioEstimate
import Paper60.CMScanWork.RatioTail
import Paper60.CMScanWork.FiniteTheta

/-! # Lemma67 (assembly of Lemma 6.7)

For primes `q ≥ 11` and `e ≥ 1`: `θ(q,e) < 1` and `θ(q,e) ≤ θ(q,1)`.

* `e = 1`: `FirstTheta`.
* `2 ≤ e ≤ 25`, `q < 2000`: `FiniteTheta` and `FirstTheta`.
* otherwise (`q ≥ 2000` or `e ≥ 26`): `RatioEstimate` gives `θ(q,e) ≤ R(q,e) θ(q,1)`,
  `RatioTail` gives `R(q,e) < 1`, and `θ(q,1) ≥ 0` (positivity, proved below) yields
  `θ(q,e) ≤ θ(q,1) < 1`. -/

namespace Paper60.CMScanWork.Lemma67

open Paper60.CMScanSpec

lemma foldr_max_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact le_trans ih (le_max_right _ _)

lemma lam_nonneg (p e : ℕ) : 0 ≤ lam p e := by
  unfold lam
  split_ifs
  · exact foldr_max_nonneg _
  · exact foldr_max_nonneg _

lemma kappa_nonneg (p e : ℕ) : 0 ≤ kappa p e := by
  unfold kappa
  exact div_nonneg (lam_nonneg p e) (Nat.cast_nonneg _)

lemma theta_nonneg (p e : ℕ) (hp : 1 ≤ p) : 0 ≤ theta p e := by
  unfold theta
  refine mul_nonneg (kappa_nonneg p e) ?_
  have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  positivity

theorem result : Paper60.CMScanSpec.Goal.Lemma67 := by
  intro q e hq h11 he
  have h1 : theta q 1 < 1 := Paper60.CMScanWork.FirstTheta.result q hq h11
  have hle : theta q e ≤ theta q 1 := by
    rcases Nat.lt_or_ge e 2 with h | h2
    · have : e = 1 := by omega
      subst this; exact le_rfl
    · by_cases hfin : q < 2000 ∧ e ≤ 25
      · exact Paper60.CMScanWork.FiniteTheta.result q e hq h11 hfin.1 h2 hfin.2
      · have htail : 2000 ≤ q ∨ 26 ≤ e := by omega
        have hR := Paper60.CMScanWork.RatioTail.result q e h11 h2 htail
        have hE := Paper60.CMScanWork.RatioEstimate.result q e hq h11 h2
        have h0 := theta_nonneg q 1 (by omega)
        calc theta q e ≤ ratioBound q e * theta q 1 := hE
          _ ≤ 1 * theta q 1 := mul_le_mul_of_nonneg_right hR.le h0
          _ = theta q 1 := one_mul _
  exact ⟨lt_of_le_of_lt hle h1, hle⟩

end Paper60.CMScanWork.Lemma67
