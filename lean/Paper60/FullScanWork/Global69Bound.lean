import Paper60.FullScanTargets
import Paper60.FullScanWork.Genus69
import Paper60.FullScanWork.Uniform69
import Paper60.FullScanWork.ScoreSound
import Paper60.FullScanWork.Full69Scan

/-! # Global69Bound: `2 B(χ) + 1 < g(X₀(n))` above 200 outside the 58 levels

Status: `result : Goal.Global69Bound`, from `of_remaining` and `Full69Scan.remaining`
(the sharded kernel scan `Remaining69`).

* `Genus69.twelve_genus` : `12 g(X₀(n)) = 12 + threshold12 n` (actual genus of the analytic curve,
  via Tau Ceti's Riemann–Hurwitz count and the closed forms of `ε₂, ε₃, ε∞`, `[SL₂(ℤ):Γ₀(n)]`).
  Hence `2 B + 1 < g ↔ 24 B < threshold12 n` (`bound_iff`).
* Outside the candidate set (`G(n) < 1`): `Uniform69.uniform`, for the exact displayed
  `paperScore` (field class numbers, Lemma 6.5 bound) and every selection of local types.
  No computation and no parity hypothesis (`of_noncandidate`).
* Inside the candidate set: `¬ flagged n` (the certified integer scan) gives `24·score < thr`
  for every even selection; `ScoreSound.result` (`paperScore ≤ score`, using `UnitParity` and
  `LocalPositive`) transfers it to `paperScore` (`of_not_flagged`).
  For `200 < n ≤ 500` the scan is `Prefix69.result` (`prefix_bound`, unconditional).
  For `n > 500` it is exactly `Full69Scan.Remaining`, proved in `Remaining69`.

Proposition 6.3 bridge (not formalized): the paper's deduction needs
`dim S₂(n,χ)^CM ≤ B(χ)` for even `χ` with the local types of `χ` (Prop. 6.3, via Ribet's
classification of CM newforms and the Hecke-character count, Lemma 6.4). Here `paperScore` is
only the displayed number `B(χ)`; no identification with CM dimensions is made. -/

namespace Paper60.FullScanWork.Global69Bound

open Paper60.FullScanSpec CongruenceSubgroup

/-- The genus inequality is the integer criterion `24 B < 12 (g - 1)`. -/
theorem bound_iff (n : ℕ) [NeZero n] (c : ℕ → ℕ) :
    2 * paperScore n c + 1 < (Analytic.genus (Gamma0 n) : ℤ) ↔
      24 * paperScore n c < threshold12 n := by
  have h := Genus69.twelve_genus n
  constructor <;> intro h' <;> omega

/-- A level that the integer scan does not flag satisfies the bound for the paper's score. -/
theorem of_not_flagged {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hf : ¬ flagged n) (c : ℕ → ℕ)
    (hc : evenSelection n c) :
    2 * paperScore n c + 1 < (Analytic.genus (Gamma0 n) : ℤ) := by
  rw [bound_iff]
  have hs := ScoreSound.result n hn c hc
  have h2 : ¬ threshold12 n ≤ 24 * score n c := fun h => hf (Or.inr ⟨c, hc, h⟩)
  push_neg at h2
  linarith

/-- Outside the candidate set the uniform bound applies (no scan needed). -/
theorem of_noncandidate {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hnc : n ∉ candidates) (c : ℕ → ℕ)
    (hc : evenSelection n c) :
    2 * paperScore n c + 1 < (Analytic.genus (Gamma0 n) : ℤ) := by
  rw [bound_iff]
  have hG : G n < 1 := by
    by_contra h
    exact hnc ⟨hn, not_lt.mp h⟩
  exact Uniform69.uniform (NeZero.ne n) hG c hc.1

/-- Unconditional part: every level `200 < n ≤ 500` outside the published list. -/
theorem prefix_bound (n : ℕ) [NeZero n] (h200 : 200 < n) (h500 : n ≤ 500)
    (hnot : n ∉ Levels.exactLevels) (c : ℕ → ℕ) (hc : evenSelection n c) :
    2 * paperScore n c + 1 < (Analytic.genus (Gamma0 n) : ℤ) := by
  by_cases hcand : n ∈ candidates
  · refine of_not_flagged (by omega) (fun hf => hnot ?_) c hc
    exact (Prefix69.result n h200 h500).mp ⟨hcand, hf⟩
  · exact of_noncandidate (by omega) hcand c hc

/-- Unconditional part: every level outside the real candidate set of Proposition 6.8. -/
theorem noncandidate_bound (n : ℕ) [NeZero n] (hn : 2 ≤ n) (hnc : n ∉ candidates)
    (c : ℕ → ℕ) (hc : evenSelection n c) :
    2 * paperScore n c + 1 < (Analytic.genus (Gamma0 n) : ℤ) :=
  of_noncandidate hn hnc c hc

/-- **Reduction.** The global bound follows from the remaining part of the integer scan. -/
theorem of_remaining (H : Full69Scan.Remaining) : Goal.Global69Bound := by
  intro n _ h200 hnot c hc
  by_cases h500 : n ≤ 500
  · exact prefix_bound n h200 h500 hnot c hc
  · by_cases hcand : n ∈ candidates
    · exact of_not_flagged (by omega) (H n hcand (by omega) hnot) c hc
    · exact of_noncandidate (by omega) hcand c hc

theorem of_full69 (H : Goal.Full69Scan) : Goal.Global69Bound :=
  of_remaining (Full69Scan.remaining_of_goal H)

/-- The global numerical bound (displayed `B(χ)`, actual genus); `Remaining` is certified by
the kernel scan `Remaining69`. -/
theorem result : Paper60.FullScanSpec.Goal.Global69Bound := of_remaining Full69Scan.remaining

end Paper60.FullScanWork.Global69Bound
