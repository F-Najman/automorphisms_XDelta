import SFScanT72i2aData

/-! # T72i2a: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T72i2a
open Paper60.OggPort.Scan.Mixed

def A5 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, -2, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![10, 0, 0, 0, 0, 4, 0, 0, 3],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 2, 0, 0, 0, 0, 0],
  ![-16, 0, 0, 0, 0, -6, 0, 0, -4],
  ![0, 0, 0, 0, -4, 0, 0, -1, 0]]
def D5 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![-8, 0, 0, 0, 0, -4, 0, 0, -3]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * jet (dilate e 29) (w i) (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem diamond5 : ∀ i k, jet (dilate e ((5 : ℕ) : ZMod 72)) (w i) (degrees k) =
    ∑ j, D5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (D5 * A5 * A5).trace = 20 := by decide +kernel

def A7 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, -4, 0, 0, 0, 0, -2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -4, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0]]
def D7 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![-8, 0, 0, 0, 0, -4, 0, 0, -3]]

theorem hecke7 : ∀ i k, q i (7 * degrees k) +
    (if 7 ∣ degrees k then ((7 : ℕ) : ℤ) * jet (dilate e 31) (w i) (degrees k / 7) else 0) =
      ∑ j, A7 j i * q j (degrees k) := by decide +kernel

theorem diamond7 : ∀ i k, jet (dilate e ((7 : ℕ) : ZMod 72)) (w i) (degrees k) =
    ∑ j, D7 j i * q j (degrees k) := by decide +kernel

theorem traceChecked7 : (D7 * A7 * A7).trace = 32 := by decide +kernel

def A11 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 4, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-16, 0, 0, 0, 0, -6, 0, 0, -4],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![32, 0, 0, 0, 0, 12, 0, 0, 8],
  ![0, 0, 0, 0, 0, 0, 0, -2, 0]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * q i (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (A11 * A11).trace = 48 := by decide +kernel

def A13 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 2, 0, 0, 0, 0, 3, 0, 0],
  ![0, 0, -2, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -4, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -4, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -4, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -2, 0],
  ![-8, 0, 0, 0, 0, -6, 0, 0, -6]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * q i (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (A13 * A13).trace = 84 := by decide +kernel

def A17 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, -5, 0, 0, -2, 0],
  ![0, 0, 0, 5, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 5, 0, 0],
  ![-18, 0, 0, 0, 0, -8, 0, 0, -7],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -10, 0, 0, 0, 0, 0],
  ![16, 0, 0, 0, 0, 6, 0, 0, 4],
  ![0, 0, 0, 0, 20, 0, 0, 9, 0]]
def D17 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![-8, 0, 0, 0, 0, -4, 0, 0, -3]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * jet (dilate e 17) (w i) (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem diamond17 : ∀ i k, jet (dilate e ((17 : ℕ) : ZMod 72)) (w i) (degrees k) =
    ∑ j, D17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (D17 * A17 * A17).trace = 212 := by decide +kernel

def A19 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-8, 0, 0, 0, 0, -5, 0, 0, -2],
  ![0, 8, 0, 0, 0, 0, 4, 0, 0],
  ![0, 0, -4, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, 8, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -4, 0],
  ![16, 0, 0, 0, 0, 2, 0, 0, 4]]
def D19 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![-8, 0, 0, 0, 0, -4, 0, 0, -3]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * jet (dilate e 19) (w i) (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem diamond19 : ∀ i k, jet (dilate e ((19 : ℕ) : ZMod 72)) (w i) (degrees k) =
    ∑ j, D19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (D19 * A19 * A19).trace = 176 := by decide +kernel

def A23 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -8, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![32, 0, 0, 0, 0, 12, 0, 0, 8],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-64, 0, 0, 0, 0, -24, 0, 0, -16],
  ![0, 0, 0, 0, 0, 0, 0, 4, 0]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * q i (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (A23 * A23).trace = 192 := by decide +kernel

def A29 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 7, 0, 0, 5, 0],
  ![0, 0, 0, -7, 0, 0, 0, 0, 0],
  ![0, 0, 6, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -7, 0, 0],
  ![-10, 0, 0, 0, 0, -2, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 14, 0, 0, 0, 0, 0],
  ![48, 0, 0, 0, 0, 18, 0, 0, 12],
  ![0, 0, 0, 0, -28, 0, 0, -17, 0]]
def D29 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![-8, 0, 0, 0, 0, -4, 0, 0, -3]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * jet (dilate e 5) (w i) (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem diamond29 : ∀ i k, jet (dilate e ((29 : ℕ) : ZMod 72)) (w i) (degrees k) =
    ∑ j, D29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (D29 * A29 * A29).trace = 500 := by decide +kernel

def A31 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![16, 0, 0, 0, 0, 7, 0, 0, 4],
  ![0, -4, 0, 0, 0, 0, -2, 0, 0],
  ![0, 0, 8, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -4, 0],
  ![0, 0, 0, 0, 0, -4, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 8, 0],
  ![-32, 0, 0, 0, 0, -10, 0, 0, -8]]
def D31 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 0, 0, 0, 1, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![-8, 0, 0, 0, 0, -4, 0, 0, -3]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * jet (dilate e 7) (w i) (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem diamond31 : ∀ i k, jet (dilate e ((31 : ℕ) : ZMod 72)) (w i) (degrees k) =
    ∑ j, D31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (D31 * A31 * A31).trace = 224 := by decide +kernel

def A37 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![10, 0, 0, 0, 0, 6, 0, 0, 2],
  ![0, -10, 0, 0, 0, 0, -6, 0, 0],
  ![0, 0, 6, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, -10, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 6, 0],
  ![-16, 0, 0, 0, 0, 0, 0, 0, -2]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * q i (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (A37 * A37).trace = 324 := by decide +kernel

end Paper60.SFScan.T72i2a
