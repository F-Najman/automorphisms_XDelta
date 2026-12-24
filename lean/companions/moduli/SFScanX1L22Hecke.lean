import SFScanX1L22Data

/-! # X1L22: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.X1L22
open Paper60.OggPort.Scan.Mixed

def A3 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 1, 0, 0, 0],
  ![-6, -5, -3, -2, -1, 0],
  ![2, 4, -1, 3, 0, 1],
  ![5, 2, 2, -1, 1, -1],
  ![4, 0, 2, -2, 1, -2],
  ![-3, 0, -2, 1, -1, 0]]
def D3 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-2, -2, -1, -1, 0, 0],
  ![6, 3, 3, 0, 1, -1],
  ![5, 4, 3, 2, 1, 0],
  ![-9, -4, -5, 0, -2, 1],
  ![-10, -4, -6, 0, -3, 2],
  ![8, 4, 4, 1, 2, 0]]

theorem hecke3 : ∀ i k, q i (3 * degrees k) +
    (if 3 ∣ degrees k then ((3 : ℕ) : ℤ) * jet (dilate e 15) (w i) (degrees k / 3) else 0) =
      ∑ j, A3 j i * q j (degrees k) := by decide +kernel

theorem diamond3 : ∀ i k, jet (dilate e ((3 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D3 j i * q j (degrees k) := by decide +kernel

theorem traceChecked3 : (D3 * A3 * A3).trace = 16 := by decide +kernel

def A5 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 0, 0, 1, 0],
  ![13, 7, 7, 2, 2, -1],
  ![4, 0, 2, -2, 1, -2],
  ![-20, -10, -10, -2, -4, 2],
  ![-30, -12, -16, 0, -9, 6],
  ![16, 6, 8, 0, 4, -2]]
def D5 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![4, 2, 2, 1, 1, 0],
  ![1, 1, 1, 0, 0, 0],
  ![1, 0, 0, -1, 0, -1],
  ![-6, -4, -3, -1, -1, 0],
  ![-16, -8, -8, -2, -3, 2],
  ![5, 2, 2, 0, 1, 0]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * jet (dilate e 9) (w i) (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem diamond5 : ∀ i k, jet (dilate e ((5 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (D5 * A5 * A5).trace = 26 := by decide +kernel

def A7 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-8, -4, -4, -2, -2, 0],
  ![-2, -2, -2, 0, 0, 0],
  ![-2, 0, 0, 2, 0, 2],
  ![12, 8, 6, 2, 2, 0],
  ![32, 16, 16, 4, 6, -4],
  ![-10, -4, -4, 0, -2, 0]]
def D7 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-5, -2, -3, 0, -1, 1],
  ![9, 5, 5, 1, 2, -1],
  ![-1, -2, 0, -2, 0, -1],
  ![-8, -4, -4, 0, -2, 1],
  ![8, 4, 4, 2, 1, 0],
  ![2, 0, 1, -1, 1, 0]]

theorem hecke7 : ∀ i k, q i (7 * degrees k) +
    (if 7 ∣ degrees k then ((7 : ℕ) : ℤ) * jet (dilate e 19) (w i) (degrees k / 7) else 0) =
      ∑ j, A7 j i * q j (degrees k) := by decide +kernel

theorem diamond7 : ∀ i k, jet (dilate e ((7 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D7 j i * q j (degrees k) := by decide +kernel

theorem traceChecked7 : (D7 * A7 * A7).trace = 24 := by decide +kernel

def A13 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-12, -8, -6, -2, -2, 2],
  ![18, 8, 10, -2, 4, -4],
  ![12, 12, 6, 6, 2, 0],
  ![-24, -12, -14, 0, -6, 2],
  ![4, 0, 0, 0, 0, 0],
  ![14, 8, 6, 2, 4, 2]]
def D13 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-4, -2, -2, 0, -1, 1],
  ![3, 1, 2, -1, 1, -1],
  ![1, 2, 0, 1, 0, 0],
  ![-3, -2, -2, 0, -1, 0],
  ![12, 4, 6, 0, 3, -2],
  ![-1, 0, -1, 0, 0, 1]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 17) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 56 := by decide +kernel

def A17 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 0, 1, -1, 0, -1],
  ![-10, -6, -6, -1, -2, 1],
  ![0, 2, 0, 3, 0, 2],
  ![14, 8, 7, 1, 3, -1],
  ![8, 4, 4, 0, 2, -2],
  ![-7, -2, -3, 1, -2, 0]]
def D17 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![4, 2, 2, 1, 1, 0],
  ![1, 1, 1, 0, 0, 0],
  ![1, 0, 0, -1, 0, -1],
  ![-6, -4, -3, -1, -1, 0],
  ![-16, -8, -8, -2, -3, 2],
  ![5, 2, 2, 0, 1, 0]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * jet (dilate e 13) (w i) (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem diamond17 : ∀ i k, jet (dilate e ((17 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (D17 * A17 * A17).trace = 14 := by decide +kernel

def A19 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![16, 6, 9, 0, 5, -3],
  ![-1, 0, -1, 1, -2, 1],
  ![11, 6, 5, 2, 2, -1],
  ![-16, -8, -8, -3, -2, 1],
  ![-84, -36, -44, -6, -20, 12],
  ![26, 12, 13, 3, 5, -3]]
def D19 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-2, -2, -1, -1, 0, 0],
  ![6, 3, 3, 0, 1, -1],
  ![5, 4, 3, 2, 1, 0],
  ![-9, -4, -5, 0, -2, 1],
  ![-10, -4, -6, 0, -3, 2],
  ![8, 4, 4, 1, 2, 0]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * jet (dilate e 7) (w i) (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem diamond19 : ∀ i k, jet (dilate e ((19 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (D19 * A19 * A19).trace = 70 := by decide +kernel

def A23 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![6, 4, 4, 2, 1, 0],
  ![-11, -7, -5, -2, -2, 1],
  ![-2, 0, -4, 0, -1, 0],
  ![8, 2, 4, -2, 2, -2],
  ![-2, -4, 0, -4, 1, -2],
  ![-6, -2, -4, 0, -2, 0]]
def D23 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * jet (dilate e 1) (w i) (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem diamond23 : ∀ i k, jet (dilate e ((23 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (D23 * A23 * A23).trace = 26 := by decide +kernel

def A29 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![16, 4, 8, -2, 4, -4],
  ![-12, -4, -8, 0, -4, 2],
  ![10, 8, 8, 6, 2, 2],
  ![4, 4, 2, 2, 2, 0],
  ![-60, -24, -32, -4, -12, 8],
  ![14, 8, 8, 4, 2, 0]]
def D29 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-5, -2, -3, 0, -1, 1],
  ![9, 5, 5, 1, 2, -1],
  ![-1, -2, 0, -2, 0, -1],
  ![-8, -4, -4, 0, -2, 1],
  ![8, 4, 4, 2, 1, 0],
  ![2, 0, 1, -1, 1, 0]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * jet (dilate e 19) (w i) (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem diamond29 : ∀ i k, jet (dilate e ((29 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (D29 * A29 * A29).trace = 80 := by decide +kernel

def A31 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-16, -8, -10, 0, -3, 4],
  ![37, 21, 21, 2, 8, -5],
  ![4, 0, 4, -4, 1, -4],
  ![-42, -22, -22, 0, -10, 4],
  ![10, 4, 4, 4, 1, 2],
  ![18, 6, 8, -2, 6, 2]]
def D31 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-4, -2, -2, 0, -1, 1],
  ![3, 1, 2, -1, 1, -1],
  ![1, 2, 0, 1, 0, 0],
  ![-3, -2, -2, 0, -1, 0],
  ![12, 4, 6, 0, 3, -2],
  ![-1, 0, -1, 0, 0, 1]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * jet (dilate e 5) (w i) (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem diamond31 : ∀ i k, jet (dilate e ((31 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (D31 * A31 * A31).trace = 114 := by decide +kernel

def A37 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-12, 0, -6, 6, -3, 6],
  ![21, 9, 15, 0, 6, -3],
  ![-12, -12, -12, -12, -3, -6],
  ![-24, -18, -12, -6, -6, 0],
  ![42, 12, 24, 0, 9, -6],
  ![-6, -6, -6, -6, 0, 0]]
def D37 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-5, -2, -3, 0, -1, 1],
  ![9, 5, 5, 1, 2, -1],
  ![-1, -2, 0, -2, 0, -1],
  ![-8, -4, -4, 0, -2, 1],
  ![8, 4, 4, 2, 1, 0],
  ![2, 0, 1, -1, 1, 0]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * jet (dilate e 3) (w i) (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem diamond37 : ∀ i k, jet (dilate e ((37 : ℕ) : ZMod 22)) (w i) (degrees k) =
    ∑ j, D37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (D37 * A37 * A37).trace = 234 := by decide +kernel

end Paper60.SFScan.X1L22
