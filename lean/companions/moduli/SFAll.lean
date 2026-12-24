import SFScanCertified
import SFScanRP37
import SFScanRP43
import SFScanRP61
import SFScanRE57
import SFScanR128
import SFScanR373
import SFScanRAll
import SFScanS2Heavy
import SFScanS2X0L84
import SFScanS2X0L100
import SFScanS2X0L108
import SFScanW45Final
import SFScanW60Final
import SFScanW63Final
import SFScanW96Final
import SFScanW128Final
import SFCMSharp
import SFTrace25Scan

/-! # Paper 60 · scan follow-up (coordinator umbrella, single import sink)

23 December 2026, coordinator Claude Opus 5.5, workers s1, s2, s3 (Claude Opus 5.5). Manuscript
`~/overleaf_automorphisms_X1/main.tex` at `fd7834f`. See `../FINAL.md`, `../NOTE.md`.

* Target 1 (§§7–8, l. 513–517, 574–585): `Paper60.SFScan.ScanOK N Δ` is the scan of `code/xdelta.m`
  (`L = 37`, `B = 60`): conditions a), b) at a good prime `ℓ ≤ 37` with `W_χ` cut out by the inert primes
  `q ≤ 60`, or the numerical gonality test c). `scan_fails_all` proves `¬ ScanOK` for every pair of
  `allCertified` (79 of the 87 printed curves, `allCertified_sub_printed`). This is the BOUNDED failure the paper
  states ("the scan leaves 87 curves"), NOT the absence of a good prime in general (`¬ RMScan.Prop41`, proved only
  for the five exceptional curves in `RMScanExceptional`). `uncertified` lists the other 8 printed curves.
* Target 2 (l. 533): `Paper60.SFCM.cm_X0_6912_le_236`, `cm_4608_l533` (392 for `⟨-1,1787,2303⟩`, 428 for
  `⟨-1,5,2303⟩`).
* Target 3 (l. 517): `Paper60.SFTrace25.trace_example_25` and companions.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Paper60.SFScan

open Paper60.IndependentWork.GenusEnumeration Paper60.RMScan

/-- Certified printed curves outside `certifiedList` (s2: 37/1, 43/1, 61/1, 57/1, 128/1, 37/3, 84/1, 100/1,
108/1; s3: 45/2, 60/2, 63/2, 96/2, 128/2). -/
def extraCertified : List (ℕ × ℕ) :=
  [(37, 0x1ffffffffe), (43, 0x7fffffffffe), (61, 0x1ffffffffffffffe), (57, 0x1b6db2db6d36db6),
   (128, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa), (37, 0x10ac804d42),
   (84, 0x8828a28a08a20a28a2822), (100, 0xa2a8aa2a8aa2a8aa2a8aa2a8a), (108, 0x8a28a28a28a28a28a28a28a28a2),
   (45, 0x1204a4094812), (60, 0x822080000020882), (63, 0x4c00ca6006530032),
   (96, 0x880022880022880022880022), (128, 0x82828282828282828282828282828282)]

/-- All printed curves on which the bounded failure of the scan is certified. -/
def allCertified : List (ℕ × ℕ) := certifiedList ++ extraCertified

theorem allCertified_shape : allCertified.length = 79 ∧ allCertified.Nodup := by
  decide +kernel

theorem allCertified_sub_printed : ∀ x ∈ allCertified, x ∈ printed := by
  have h : allCertified.all (fun x => decide (x ∈ printed)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- The printed curves NOT certified here (8): X₀(144); 144/2, 69/2, 120/2, 192/2, 72/2 (genus 13), 72/4, 75/4. -/
def uncertified : List (ℕ × ℕ) := printed.filter (fun x => !(allCertified.contains x))

theorem uncertified_length : uncertified.length = 8 := by decide +kernel

/-- **Bounded failure of the §§7–8 scan on 79 of the 87 printed curves** (main.tex l. 574–585): for every
`(N, m) ∈ allCertified`, the scan of `xdelta.m` (good `ℓ ≤ 37`, `W_χ` via inert `q ≤ 60`, a), b), c)) finds no
witness for `X_Δ(N)`, `Δ = maskSub m`. Not `¬ Prop41`. -/
theorem scan_fails_all : ∀ N m, (N, m) ∈ allCertified →
    ∀ [NeZero N] (hv : validB N m = true), ¬ ScanOK N (maskSub m hv) := by
  intro N m hx _ hv
  rcases List.mem_append.mp hx with h | h
  · exact scan_fails_certified N m h hv
  · simp only [extraCertified, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact RP37.scan_fails
    · exact RP43.scan_fails
    · exact RP61.scan_fails
    · exact RE57.scan_fails
    · exact R128.scan_fails
    · exact R373.scan_fails
    · exact S2X0L84.scan_fails
    · exact S2X0L100.scan_fails
    · exact S2X0L108.scan_fails
    · exact W45.scan_fails
    · exact W60.scan_fails
    · exact W63.scan_fails
    · exact W96.scan_fails
    · exact W128.scan_fails

end Paper60.SFScan

#print axioms Paper60.SFScan.allCertified_shape
#print axioms Paper60.SFScan.allCertified_sub_printed
#print axioms Paper60.SFScan.uncertified_length
#print axioms Paper60.SFScan.scan_fails_all
#print axioms Paper60.SFScan.scan_fails_certified
#print axioms Paper60.SFScan.not_scanOK_of_trace_le
#print axioms Paper60.SFScan.not_scanOK_of_failsAt
#print axioms Paper60.SFScan.not_condC_of_printed
#print axioms Paper60.SFScan.cmTraceBound_nonneg
#print axioms Paper60.SFCM.cm_X0_6912_le_236
#print axioms Paper60.SFCM.cm_4608_a_le_392
#print axioms Paper60.SFCM.cm_4608_b_le_428
#print axioms Paper60.SFCM.cm_4608_l533
#print axioms Paper60.SFCM.cm_4608_index_two_le_428
#print axioms Paper60.SFTrace25.trace_example_25
#print axioms Paper60.SFTrace25.trace_example_25_pm
#print axioms Paper60.SFTrace25.trace_example_25_both
#print axioms Paper60.SFTrace25.trace_example_25_orbit
#print axioms Paper60.SFTrace25.trace_example_25_fieldTrace
#print axioms Paper60.SFTrace25.trace_example_25_scan
#print axioms Paper60.SFTrace25.scan_trace_25
#print axioms Paper60.SFTrace25.fullTrace_25
