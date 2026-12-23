import SFScanWJet600

/-! # SFScanWJetP · eta-quotient jets through degree 599 with provided quotients (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. As `SFScanWJet600`, but each division by
an Euler factor `∏ (1 - q^{dn})` is certified by MULTIPLYING a provided candidate quotient `b`
(`sparseMul d b = a`, `represents_sparseDiv`) instead of computing it with `invEuler` in the kernel.
The provided lists are untrusted data; only the multiplications are checked.
-/

set_option autoImplicit false

namespace Paper60.SFScan.WJet600

open PowerSeries

/-- Run the steps, taking the quotient of each division from the list `bs`. -/
def runP : List (ℕ × Bool) → Jet → List Jet → Jet
  | [], a, _ => a
  | (d, true) :: ds, a, bs => runP ds (sparseMul d a) bs
  | (_, false) :: ds, _, b :: bs => runP ds b bs
  | (_, false) :: _, a, [] => a

/-- Check: every division is certified by multiplication. -/
def chkP : List (ℕ × Bool) → Jet → List Jet → Bool
  | [], _, _ => true
  | (d, true) :: ds, a, bs => (d != 0) && chkP ds (sparseMul d a) bs
  | (d, false) :: ds, a, b :: bs => (d != 0) && (sparseMul d b == a) && chkP ds b bs
  | (_, false) :: _, _, [] => false

theorem represents_runP : ∀ (ds : List (ℕ × Bool)) (a : Jet) (bs : List Jet) (p : PowerSeries ℤ),
    represents a p → chkP ds a bs = true → represents (runP ds a bs) (stepProduct ds p)
  | [], _, _, _, ha, _ => ha
  | (d, true) :: ds, a, bs, p, ha, h => by
    simp only [chkP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hd, h⟩ := h
    simp only [runP, stepProduct, euler, dif_neg hd]
    exact represents_runP ds _ bs _ (represents_sparseMul ha d hd) h
  | (d, false) :: ds, a, b :: bs, p, ha, h => by
    simp only [chkP, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, hs⟩, h⟩ := h
    simp only [runP, stepProduct, euler, dif_neg hd]
    exact represents_runP ds _ bs _ (represents_sparseDiv hd ha hs) h
  | (_, false) :: _, _, [], _, _, h => by simp [chkP] at h

/-- **The certified jet is the Euler series of the eta quotient through degree 599.** -/
theorem coeff_etaJetP {N : ℕ} (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ) (bs : List Jet)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (hc : chkP (stepsFor ds r) (mono order) bs = true) (n : ℕ) (hnL : n < 600) :
    coeff n (Paper60.etaEulerSeries N r order) = (runP (stepsFor ds r) (mono order) bs).getD n 0 := by
  have h := represents_runP (stepsFor ds r) (mono order) bs _ (represents_mono order) hc
  rw [stepProduct_stepsFor ds r order hd hn] at h
  exact (h n (by rw [L_eq]; exact hnL)).symm

end Paper60.SFScan.WJet600

#print axioms Paper60.SFScan.WJet600.coeff_etaJetP
