import SFScanT56i2Data

/-! # T56i2: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T56i2
open Paper60.OggPort.Scan.Mixed

def A3 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![3, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![-3, 0, -2, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, -2, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -2]]

theorem hecke3 : ∀ i k, q i (3 * degrees k) +
    (if 3 ∣ degrees k then ((3 : ℕ) : ℤ) * q i (degrees k / 3) else 0) =
      ∑ j, A3 j i * q j (degrees k) := by decide +kernel

theorem traceChecked3 : (A3 * A3).trace = 16 := by decide +kernel

def A5 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-3, 0, -2, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![9, 0, 6, 0, 2, 0, 0, 3, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-3, 0, -2, 0, -1, 0, 0, -1, 0],
  ![-6, 0, -4, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
def D5 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![2, 0, 1, 0, 1, 0, 0, 1, 0],
  ![0, -1, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, -1, 0, -1, 0, -1, 0, 0],
  ![-3, 0, -3, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * jet (dilate e 45) (w i) (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem diamond5 : ∀ i k, jet (dilate e ((5 : ℕ) : ZMod 56)) (w i) (degrees k) =
    ∑ j, D5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (D5 * A5 * A5).trace = 20 := by decide +kernel

def A11 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-3, 0, -3, 0, -3, 0, -2, -1, 0],
  ![0, 2, 0, 4, 0, 1, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -8, 0, -2, 0, -4, 0, 0, -1],
  ![-6, 0, -4, 0, -4, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-4, 0, -5, 0, -5, 0, 0, -6, 0],
  ![9, 0, 9, 0, 9, 0, 6, 3, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
def D11 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![2, 0, 1, 0, 1, 0, 0, 1, 0],
  ![0, -1, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, -1, 0, -1, 0, -1, 0, 0],
  ![-3, 0, -3, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * jet (dilate e 51) (w i) (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem diamond11 : ∀ i k, jet (dilate e ((11 : ℕ) : ZMod 56)) (w i) (degrees k) =
    ∑ j, D11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (D11 * A11 * A11).trace = 128 := by decide +kernel

def A13 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 2, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![3, 0, -2, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2],
  ![3, 0, 2, 0, 2, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, -4, 0, 0, 0],
  ![-3, 0, 0, 0, -1, 0, 0, -1, 0],
  ![-6, 0, -2, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -4]]
def D13 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![2, 0, 1, 0, 1, 0, 0, 1, 0],
  ![0, -1, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, -1, 0, -1, 0, -1, 0, 0],
  ![-3, 0, -3, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 13) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 56)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 52 := by decide +kernel

def A17 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-3, 0, -5, 0, -3, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, -3, 0, 0, 0],
  ![-6, 0, 2, 0, 0, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -3],
  ![-6, 0, -4, 0, -6, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 6, 0, 0, 0],
  ![6, 0, 1, 0, 3, 0, 0, 2, 0],
  ![15, 0, 7, 0, 9, 0, 0, 5, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 6]]
def D17 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![2, 0, 1, 0, 1, 0, 0, 1, 0],
  ![0, -1, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, -1, 0, -1, 0, -1, 0, 0],
  ![-3, 0, -3, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * jet (dilate e 33) (w i) (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem diamond17 : ∀ i k, jet (dilate e ((17 : ℕ) : ZMod 56)) (w i) (degrees k) =
    ∑ j, D17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (D17 * A17 * A17).trace = 148 := by decide +kernel

def A19 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![6, 0, 3, 0, 4, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0],
  ![-3, 0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1],
  ![15, 0, 10, 0, 8, 0, 0, 5, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![-6, 0, -5, 0, -4, 0, 0, -2, 0],
  ![-18, 0, -13, 0, -12, 0, 0, -6, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * q i (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (A19 * A19).trace = 80 := by decide +kernel

def A23 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 3, 0, 1, 0, 2, 1, 0],
  ![0, -2, 0, -4, 0, -1, 0, 0, -2],
  ![6, 0, 4, 0, 0, 0, 0, 2, 0],
  ![0, 8, 0, 2, 0, 4, 0, 0, 1],
  ![-12, 0, -8, 0, 0, 0, 0, -4, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10, 0, 9, 0, 7, 0, 0, 8, 0],
  ![3, 0, -1, 0, -3, 0, -6, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
def D23 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![2, 0, 1, 0, 1, 0, 0, 1, 0],
  ![0, -1, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, -1, 0, -1, 0, -1, 0, 0],
  ![-3, 0, -3, 0, -3, 0, 0, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * jet (dilate e 39) (w i) (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem diamond23 : ∀ i k, jet (dilate e ((23 : ℕ) : ZMod 56)) (w i) (degrees k) =
    ∑ j, D23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (D23 * A23 * A23).trace = 176 := by decide +kernel

def A29 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![4, 0, 6, 0, 4, 0, 0, 2, 0],
  ![0, -2, 0, 0, 0, 2, 0, 0, 0],
  ![6, 0, -2, 0, 0, 0, 0, 2, 0],
  ![0, 0, 0, -2, 0, 0, 0, 0, 2],
  ![6, 0, 4, 0, 6, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, -6, 0, 0, 0],
  ![-6, 0, -2, 0, -4, 0, -2, -2, 0],
  ![-18, 0, -10, 0, -12, 0, 0, -8, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -6]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * q i (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (A29 * A29).trace = 164 := by decide +kernel

def A31 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![6, 0, 6, 0, 4, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![6, 0, 0, 0, 0, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2],
  ![6, 0, 4, 0, 8, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, -4, 0, 0, 0],
  ![-6, 0, -2, 0, -4, 0, 0, -2, 0],
  ![-18, 0, -10, 0, -12, 0, 0, -6, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -4]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * q i (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (A31 * A31).trace = 128 := by decide +kernel

def A37 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-6, 0, -6, 0, -4, 0, 0, -4, 0],
  ![0, 6, 0, 0, 0, 2, 0, 0, 0],
  ![-6, 0, -2, 0, 0, 0, 0, -2, 0],
  ![0, 0, 0, 6, 0, 0, 0, 0, 2],
  ![6, 0, 4, 0, -2, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 2, 0, 4, 0, 6, 0, 0],
  ![12, 0, 10, 0, 12, 0, 0, 10, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * q i (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (A37 * A37).trace = 196 := by decide +kernel

end Paper60.SFScan.T56i2
