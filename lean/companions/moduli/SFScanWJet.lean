import Paper60.IndependentWork.Eta105Closure.Result
import Paper60.EtaEulerExpansion

/-! # SFScanWJet · eta-quotient jets through degree 357 at any level (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. The library's level-independent jet
machinery of `IndependentWork.Eta105Closure` (truncation `L = 358`, kernel-checked `run`/`chk`,
`represents_run`) is applied to the Euler series `etaEulerSeries N r order` of an arbitrary eta
quotient, with the divisors of `N` listed in `ds` (the same bridge as
`SectionSeven.Residual.represents_etaJet`, which is tied to truncation `117`).
-/

set_option autoImplicit false

namespace Paper60.SFScan.WJet

open PowerSeries Paper60.IndependentWork.Eta105Closure

/-- Numerator and denominator Euler factors for the listed divisors. -/
def stepsFor (ds : List ℕ) (r : ℕ → ℤ) : List (ℕ × Bool) :=
  ds.flatMap fun d ↦ List.replicate (r d).natAbs (d, decide (0 ≤ r d))

/-- The jet (coefficients `0, …, 357`) of `q^order ∏_{d ∈ ds} ∏_n (1 - q^{dn})^{r d}`. -/
def etaJet (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ) : Jet :=
  run (stepsFor ds r) (mono order)

theorem stepProduct_stepsFor {N : ℕ} (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup) :
    stepProduct (stepsFor ds r) (X ^ order) = Paper60.etaEulerSeries N r order := by
  have hz : ∀ p ∈ ds.map (fun d ↦ (d, r d)), p.1 ≠ 0 := by
    intro p hp
    obtain ⟨d, hds, rfl⟩ := List.mem_map.mp hp
    have hm : d ∈ N.divisors := by rw [← hd]; exact List.mem_toFinset.mpr hds
    exact (Nat.pos_of_mem_divisors hm).ne'
  rw [stepProduct_eq_prod]
  rw [show stepsFor ds r = (ds.map fun d ↦ (d, r d)).flatMap
      (fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2))) by
    simp [stepsFor, List.flatMap_map]]
  rw [flatMap_prod _ hz, List.map_map, ← List.prod_toFinset _ hn, hd, Paper60.etaEulerSeries,
    mul_comm]
  rfl

/-- **The kernel-checked jet is the Euler series of the eta quotient through degree 357.** -/
theorem coeff_etaJet {N : ℕ} (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (hc : chk (stepsFor ds r) (mono order) = true) (n : ℕ) (hnL : n < 358) :
    coeff n (Paper60.etaEulerSeries N r order) = (etaJet ds r order).getD n 0 := by
  have h := represents_run (stepsFor ds r) (mono order) _ (represents_mono order) hc
  rw [stepProduct_stepsFor ds r order hd hn] at h
  exact (h n (by rw [L_eq]; exact hnL)).symm

end Paper60.SFScan.WJet

#print axioms Paper60.SFScan.WJet.coeff_etaJet
