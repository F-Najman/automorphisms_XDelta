import SFScanT31i5Data

/-! # T31i5: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T31i5
open Paper60.OggPort.Scan.Mixed

def A2 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 1, 0, 0, 0, 0],
  ![0, -2, -2, -1, 0, 0],
  ![0, 0, 0, 0, 0, 1],
  ![1, 1, 1, 1, 1, 0],
  ![-2, -1, -1, -2, -2, -1],
  ![1, -1, 2, 3, 2, 1]]
def D2 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 1, 1, 1, 1, 0],
  ![-1, -1, -2, -2, -1, 0],
  ![2, 1, 1, 1, 1, 1],
  ![-2, 0, 1, 1, 0, -1],
  ![0, -1, -2, -3, -2, 0],
  ![0, -1, 0, 1, 1, 1]]

theorem hecke2 : ∀ i k, q i (2 * degrees k) +
    (if 2 ∣ degrees k then ((2 : ℕ) : ℤ) * jet (dilate e 16) (w i) (degrees k / 2) else 0) =
      ∑ j, A2 j i * q j (degrees k) := by decide +kernel

theorem diamond2 : ∀ i k, jet (dilate e ((2 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D2 j i * q j (degrees k) := by decide +kernel

theorem traceChecked2 : (D2 * A2 * A2).trace = 9 := by decide +kernel

def A3 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1],
  ![1, 1, -1, -1, 0, -1],
  ![-3, -1, 0, -1, -2, -1],
  ![4, 1, 1, 3, 3, 2],
  ![-2, -1, -5, -5, -3, -2]]
def D3 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, -1, -1, -1, 0, 0],
  ![-1, 1, 1, 0, -1, -1],
  ![2, 0, 1, 2, 2, 1],
  ![-3, -1, -1, -2, -2, -1],
  ![3, 1, 0, 1, 1, 1],
  ![-1, 1, 2, 1, 0, 0]]

theorem hecke3 : ∀ i k, q i (3 * degrees k) +
    (if 3 ∣ degrees k then ((3 : ℕ) : ℤ) * jet (dilate e 21) (w i) (degrees k / 3) else 0) =
      ∑ j, A3 j i * q j (degrees k) := by decide +kernel

theorem diamond3 : ∀ i k, jet (dilate e ((3 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D3 j i * q j (degrees k) := by decide +kernel

theorem traceChecked3 : (D3 * A3 * A3).trace = 16 := by decide +kernel

def A5 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 0, 0, 1, 0],
  ![-2, -1, -1, -2, -2, -1],
  ![4, 1, 1, 3, 3, 2],
  ![-5, -1, 0, -2, -2, -2],
  ![3, 0, -2, -2, -2, 1],
  ![-1, 0, 2, 2, 1, 0]]
def D5 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * jet (dilate e 25) (w i) (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem diamond5 : ∀ i k, jet (dilate e ((5 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (D5 * A5 * A5).trace = 16 := by decide +kernel

def A7 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-6, -3, -1, -1, -2, -2],
  ![1, 3, 3, 0, -1, -1],
  ![-2, 0, 3, 6, 2, -1],
  ![1, -3, -5, -8, -2, 1],
  ![3, 3, 2, 5, 1, 1],
  ![1, 3, 2, -1, 0, 0]]
def D7 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, -1, -2, -1, 0],
  ![0, -1, -1, 0, 0, 0],
  ![1, 0, 0, 0, 1, 1],
  ![-2, 0, 0, -1, -2, -1],
  ![3, 1, 1, 3, 3, 1],
  ![-1, -1, 1, 1, 0, 0]]

theorem hecke7 : ∀ i k, q i (7 * degrees k) +
    (if 7 ∣ degrees k then ((7 : ℕ) : ℤ) * jet (dilate e 9) (w i) (degrees k / 7) else 0) =
      ∑ j, A7 j i * q j (degrees k) := by decide +kernel

theorem diamond7 : ∀ i k, jet (dilate e ((7 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D7 j i * q j (degrees k) := by decide +kernel

theorem traceChecked7 : (D7 * A7 * A7).trace = 54 := by decide +kernel

def A11 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, 4, 2, 0, 0, 0],
  ![0, -6, -8, -4, 0, 2],
  ![2, 2, 0, -2, 0, 2],
  ![-2, 2, 4, 4, 0, -2],
  ![0, -2, -2, -2, 0, 0],
  ![0, -6, -2, 2, 2, 2]]
def D11 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, -1, -2, -1, 0],
  ![0, -1, -1, 0, 0, 0],
  ![1, 0, 0, 0, 1, 1],
  ![-2, 0, 0, -1, -2, -1],
  ![3, 1, 1, 3, 3, 1],
  ![-1, -1, 1, 1, 0, 0]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * jet (dilate e 17) (w i) (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem diamond11 : ∀ i k, jet (dilate e ((11 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (D11 * A11 * A11).trace = 64 := by decide +kernel

def A13 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![6, 3, 4, 7, 5, 2],
  ![-1, 0, 0, 0, 1, 1],
  ![-1, 0, -3, -6, -5, -2],
  ![5, 3, 5, 11, 8, 2],
  ![-12, -6, -5, -14, -10, -4],
  ![2, 0, -5, -2, 0, 0]]
def D13 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, -1, -1, -1, 0, 0],
  ![-1, 1, 1, 0, -1, -1],
  ![2, 0, 1, 2, 2, 1],
  ![-3, -1, -1, -2, -2, -1],
  ![3, 1, 0, 1, 1, 1],
  ![-1, 1, 2, 1, 0, 0]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 12) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 66 := by decide +kernel

def A17 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![5, -3, -5, -3, 2, 3],
  ![-4, 3, 7, 5, -1, -4],
  ![6, -3, -3, -1, 3, 3],
  ![-7, 0, 0, 0, -3, -2],
  ![4, 1, 0, -1, 1, 1],
  ![-4, 5, 8, 5, -1, -3]]
def D17 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, 0, -1, 0, 1, 1],
  ![-1, 0, 1, 1, 0, -1],
  ![1, -1, -1, -1, 0, 1],
  ![0, 1, 1, 2, 1, 0],
  ![-2, -1, -1, -3, -2, -1],
  ![0, 1, 3, 3, 1, 0]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * jet (dilate e 11) (w i) (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem diamond17 : ∀ i k, jet (dilate e ((17 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (D17 * A17 * A17).trace = 64 := by decide +kernel

def A19 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-2, 0, -3, -8, -5, 0],
  ![2, -5, -3, 2, 2, 2],
  ![1, 0, -4, -4, 1, 1],
  ![-6, 0, 0, -5, -8, -3],
  ![13, 5, 7, 17, 15, 5],
  ![-5, -5, -3, -3, -4, -4]]
def D19 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 1, 1, 1, 1, 0],
  ![-1, -1, -2, -2, -1, 0],
  ![2, 1, 1, 1, 1, 1],
  ![-2, 0, 1, 1, 0, -1],
  ![0, -1, -2, -3, -2, 0],
  ![0, -1, 0, 1, 1, 1]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * jet (dilate e 18) (w i) (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem diamond19 : ∀ i k, jet (dilate e ((19 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (D19 * A19 * A19).trace = 110 := by decide +kernel

def A23 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-9, 1, 1, -3, -8, -5],
  ![8, -1, -7, -3, 3, 4],
  ![-12, 1, 7, 3, -3, -3],
  ![13, 0, -4, -4, 1, 4],
  ![-2, 3, 6, 13, 9, -1],
  ![6, -5, -2, -1, 3, 7]]
def D23 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, 0, -1, 0, 1, 1],
  ![-1, 0, 1, 1, 0, -1],
  ![1, -1, -1, -1, 0, 1],
  ![0, 1, 1, 2, 1, 0],
  ![-2, -1, -1, -3, -2, -1],
  ![0, 1, 3, 3, 1, 0]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * jet (dilate e 27) (w i) (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem diamond23 : ∀ i k, jet (dilate e ((23 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (D23 * A23 * A23).trace = 176 := by decide +kernel

def A29 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![13, 1, 3, 11, 12, 4],
  ![-9, 6, 5, -2, -5, -5],
  ![10, 0, 2, 2, 2, 3],
  ![-5, 1, 5, 13, 8, -1],
  ![-13, -9, -14, -31, -22, -5],
  ![1, 7, 6, 7, 4, 3]]
def D29 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 1, 1, 1, 1, 0],
  ![-1, -1, -2, -2, -1, 0],
  ![2, 1, 1, 1, 1, 1],
  ![-2, 0, 1, 1, 0, -1],
  ![0, -1, -2, -3, -2, 0],
  ![0, -1, 0, 1, 1, 1]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * jet (dilate e 15) (w i) (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem diamond29 : ∀ i k, jet (dilate e ((29 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (D29 * A29 * A29).trace = 290 := by decide +kernel

def A37 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-1, 0, -2, -2, -1, 1],
  ![1, -3, 1, 3, 2, 0],
  ![-2, -2, -5, -4, -2, 0],
  ![3, 2, 1, 0, 1, 1],
  ![-2, 0, 2, 2, 0, -1],
  ![0, 0, 2, 2, 0, -3]]
def D37 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * jet (dilate e 26) (w i) (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem diamond37 : ∀ i k, jet (dilate e ((37 : ℕ) : ZMod 31)) (w i) (degrees k) =
    ∑ j, D37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (D37 * A37 * A37).trace = 44 := by decide +kernel

end Paper60.SFScan.T31i5
