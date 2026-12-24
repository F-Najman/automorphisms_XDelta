import SFScanT48i2bData

/-! # T48i2b: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T48i2b
open Paper60.OggPort.Scan.Mixed

def A5 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0],
  ![0, -2, 0, -2, 0, 0, 0],
  ![-2, 0, -2, 0, -1, 0, -2],
  ![0, 2, 0, 0, 0, 2, 0],
  ![4, 0, 0, 0, 0, 0, 4],
  ![0, 2, 0, 0, 0, 0, 0],
  ![-4, 0, 0, 0, -2, 0, -2]]
def D5 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, -1, 0],
  ![2, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, -1, 0, 0, 0],
  ![-4, 0, 0, 0, -1, 0, -2],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * jet (dilate e 29) (w i) (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem diamond5 : ∀ i k, jet (dilate e ((5 : ℕ) : ZMod 48)) (w i) (degrees k) =
    ∑ j, D5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (D5 * A5 * A5).trace = 28 := by decide +kernel

def A7 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 1],
  ![0, -1, 0, 1, 0, -1, 0],
  ![2, 0, 0, 0, 1, 0, 1],
  ![0, 0, 0, -2, 0, 0, 0],
  ![-4, 0, 0, 0, -2, 0, -2],
  ![0, -1, 0, -1, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, -2]]

theorem hecke7 : ∀ i k, q i (7 * degrees k) +
    (if 7 ∣ degrees k then ((7 : ℕ) : ℤ) * q i (degrees k / 7) else 0) =
      ∑ j, A7 j i * q j (degrees k) := by decide +kernel

theorem traceChecked7 : (A7 * A7).trace = 16 := by decide +kernel

def A11 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![-4, 0, -4, 0, -2, 0, -2],
  ![0, 2, 0, 2, 0, -2, 0],
  ![-4, 0, 0, 0, 0, 0, -2],
  ![0, 0, 0, 0, 0, 0, 0],
  ![8, 0, 8, 0, 4, 0, 4],
  ![0, -2, 0, -2, 0, 2, 0],
  ![0, 0, 0, 0, 0, 0, 0]]
def D11 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, -1, 0],
  ![2, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, -1, 0, 0, 0],
  ![-4, 0, 0, 0, -1, 0, -2],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * jet (dilate e 35) (w i) (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem diamond11 : ∀ i k, jet (dilate e ((11 : ℕ) : ZMod 48)) (w i) (degrees k) =
    ∑ j, D11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (D11 * A11 * A11).trace = 48 := by decide +kernel

def A13 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![-6, 0, 0, 0, -2, 0, -3],
  ![0, 1, 0, 1, 0, 3, 0],
  ![-2, 0, -2, 0, -1, 0, 1],
  ![0, -4, 0, 0, 0, -4, 0],
  ![4, 0, 0, 0, 0, 0, -2],
  ![0, -1, 0, 3, 0, -3, 0],
  ![8, 0, 0, 0, 4, 0, 4]]
def D13 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, -1, 0],
  ![2, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, -1, 0, 0, 0],
  ![-4, 0, 0, 0, -1, 0, -2],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 37) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 48)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 76 := by decide +kernel

def A17 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![2, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 2, 0, -2, 0],
  ![4, 0, 2, 0, 2, 0, 2],
  ![0, 0, 0, -2, 0, 0, 0],
  ![-8, 0, 0, 0, -2, 0, -4],
  ![0, -2, 0, -2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -2]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * q i (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (A17 * A17).trace = 28 := by decide +kernel

def A19 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![8, 0, 4, 0, 4, 0, 4],
  ![0, -4, 0, -4, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 0],
  ![0, 4, 0, 0, 0, 4, 0],
  ![-8, 0, -8, 0, -4, 0, 0],
  ![0, 4, 0, 0, 0, 0, 0],
  ![-8, 0, 0, 0, -4, 0, -4]]
def D19 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, -1, 0],
  ![2, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, -1, 0, 0, 0],
  ![-4, 0, 0, 0, -1, 0, -2],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * jet (dilate e 43) (w i) (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem diamond19 : ∀ i k, jet (dilate e ((19 : ℕ) : ZMod 48)) (w i) (degrees k) =
    ∑ j, D19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (D19 * A19 * A19).trace = 112 := by decide +kernel

def A23 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![8, 0, 8, 0, 4, 0, 2],
  ![0, -2, 0, -6, 0, 6, 0],
  ![4, 0, 0, 0, -2, 0, 2],
  ![0, 0, 0, 4, 0, 0, 0],
  ![-8, 0, -16, 0, -4, 0, -4],
  ![0, 6, 0, 6, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 4]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * q i (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (A23 * A23).trace = 256 := by decide +kernel

def A29 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 0, 0, 0, -3, 0, 0],
  ![0, 6, 0, 6, 0, 0, 0],
  ![6, 0, 6, 0, 3, 0, 6],
  ![0, -6, 0, 0, 0, -6, 0],
  ![-12, 0, 0, 0, 0, 0, -12],
  ![0, -6, 0, 0, 0, 0, 0],
  ![12, 0, 0, 0, 6, 0, 6]]
def D29 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, -1, 0],
  ![2, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, -1, 0, 0, 0],
  ![-4, 0, 0, 0, -1, 0, -2],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * jet (dilate e 5) (w i) (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem diamond29 : ∀ i k, jet (dilate e ((29 : ℕ) : ZMod 48)) (w i) (degrees k) =
    ∑ j, D29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (D29 * A29 * A29).trace = 252 := by decide +kernel

def A31 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![-8, 0, -8, 0, -4, 0, -5],
  ![0, 5, 0, 3, 0, -3, 0],
  ![-10, 0, 0, 0, -1, 0, -5],
  ![0, 0, 0, 2, 0, 0, 0],
  ![20, 0, 16, 0, 10, 0, 10],
  ![0, -3, 0, -3, 0, 5, 0],
  ![0, 0, 0, 0, 0, 0, 2]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * q i (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (A31 * A31).trace = 208 := by decide +kernel

def A37 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![14, 0, 0, 0, 4, 0, 7],
  ![0, -1, 0, -1, 0, -7, 0],
  ![6, 0, 6, 0, 3, 0, -1],
  ![0, 8, 0, 0, 0, 8, 0],
  ![-12, 0, 0, 0, 0, 0, 2],
  ![0, 1, 0, -7, 0, 7, 0],
  ![-16, 0, 0, 0, -8, 0, -8]]
def D37 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, -1, 0],
  ![2, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, -1, 0, 0, 0],
  ![-4, 0, 0, 0, -1, 0, -2],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * jet (dilate e 13) (w i) (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem diamond37 : ∀ i k, jet (dilate e ((37 : ℕ) : ZMod 48)) (w i) (degrees k) =
    ∑ j, D37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (D37 * A37 * A37).trace = 364 := by decide +kernel

end Paper60.SFScan.T48i2b
