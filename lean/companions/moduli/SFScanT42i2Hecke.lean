import SFScanT42i2Data

/-! # T42i2: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T42i2
open Paper60.OggPort.Scan.Mixed

def A5 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![-3, -3, -2, -1, -1, 0, -2, -1, 0],
  ![0, 3, 0, 3, 0, 0, 0, 0, 1],
  ![3, 3, 3, 2, 1, 1, 1, 1, 1],
  ![-3, -6, -5, -7, -3, -1, -2, -2, -2],
  ![3, 3, 3, 4, 1, -1, 2, 2, 1],
  ![6, 3, 6, 3, 2, 0, 3, 3, 0],
  ![-6, -6, -5, -7, -3, -1, 1, -2, -2],
  ![0, 0, 0, 0, 0, 0, 0, 0, -2]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * q i (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (A5 * A5).trace = 36 := by decide +kernel

def A11 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![6, 6, 6, 4, 4, 2, 2, 2, 1],
  ![3, 3, 1, 2, 0, -1, 1, 1, 1],
  ![-12, -12, -8, -8, -4, 0, -4, -4, -3],
  ![0, 0, 0, 0, 0, 0, 0, 0, -2],
  ![9, 9, 7, 6, 4, 1, 3, 3, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![12, 12, 4, 8, 0, -4, 4, 4, 4]]
def D11 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 2, 3, 1, 0, 1, 1, 1],
  ![2, 2, 2, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, -1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, 0, -1, -1, -1],
  ![-3, -3, -1, -2, -1, 1, -1, -1, -1],
  ![3, 3, 2, 3, 2, 1, 0, 1, 1],
  ![1, 0, 1, 1, 1, 1, -1, 0, 0],
  ![-6, -3, -6, -3, -3, 0, -3, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * jet (dilate e 23) (w i) (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem diamond11 : ∀ i k, jet (dilate e ((11 : ℕ) : ZMod 42)) (w i) (degrees k) =
    ∑ j, D11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (D11 * A11 * A11).trace = 48 := by decide +kernel

def A13 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-2, 0, -1, -1, -1, -1, -1, 0, -1],
  ![2, 0, 0, 2, -1, 0, 0, 0, 0],
  ![3, 3, 3, 6, 3, 3, 0, 2, 2],
  ![1, 3, 0, -1, -1, -2, 2, 1, 0],
  ![-9, -6, -7, -5, -3, 1, -4, -4, 1],
  ![-6, -9, -2, -9, -2, -2, 0, -2, -3],
  ![-14, -15, -11, -16, -6, -1, -4, -5, -4],
  ![21, 15, 15, 12, 9, -3, 9, 5, 2],
  ![-12, -12, -4, -8, 0, 4, -4, -4, -2]]
def D13 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 2, 3, 1, 0, 1, 1, 1],
  ![2, 2, 2, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, -1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, 0, -1, -1, -1],
  ![-3, -3, -1, -2, -1, 1, -1, -1, -1],
  ![3, 3, 2, 3, 2, 1, 0, 1, 1],
  ![1, 0, 1, 1, 1, 1, -1, 0, 0],
  ![-6, -3, -6, -3, -3, 0, -3, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 13) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 42)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 100 := by decide +kernel

def A17 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 0, 3, 3, 1, 3, 0, 0, -1],
  ![-21, -18, -17, -17, -11, -5, -4, -6, -4],
  ![-3, -9, 2, -11, 0, -2, 2, -1, -6],
  ![27, 24, 17, 19, 11, 1, 8, 8, 7],
  ![15, 21, 13, 20, 6, -1, 7, 7, 9],
  ![-24, -24, -25, -17, -12, 1, -13, -10, -3],
  ![0, 3, -6, 3, -1, 0, -3, -3, 4],
  ![-15, -6, -11, -1, -3, 5, -14, -2, 0],
  ![-12, -12, -4, -8, 0, 4, -4, -4, -6]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * q i (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (A17 * A17).trace = 244 := by decide +kernel

def A19 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 1, 0, 1],
  ![5, 6, 5, 3, 4, 1, 2, 2, 1],
  ![-3, -3, -4, -5, -3, -2, -1, -2, -1],
  ![-8, -9, -5, -4, -2, 1, -4, -3, -2],
  ![6, 3, 6, 3, 3, 0, 3, 3, -2],
  ![9, 12, 6, 10, 4, 2, 2, 3, 3],
  ![10, 12, 9, 13, 5, 1, 3, 4, 3],
  ![-12, -9, -8, -7, -6, 2, -5, -3, -1],
  ![12, 12, 4, 8, 0, -4, 4, 4, 4]]
def D19 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 2, 3, 1, 0, 1, 1, 1],
  ![2, 2, 2, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, -1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, 0, -1, -1, -1],
  ![-3, -3, -1, -2, -1, 1, -1, -1, -1],
  ![3, 3, 2, 3, 2, 1, 0, 1, 1],
  ![1, 0, 1, 1, 1, 1, -1, 0, 0],
  ![-6, -3, -6, -3, -3, 0, -3, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * jet (dilate e 31) (w i) (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem diamond19 : ∀ i k, jet (dilate e ((19 : ℕ) : ZMod 42)) (w i) (degrees k) =
    ∑ j, D19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (D19 * A19 * A19).trace = 80 := by decide +kernel

def A23 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-3, 0, -5, -1, -3, -1, -2, -2, 0],
  ![9, 12, 7, 11, 3, -1, 4, 4, 3],
  ![-12, -12, -7, -11, -6, 1, -1, -4, -3],
  ![9, 6, 7, 5, 3, -1, 4, 4, 0],
  ![3, 3, 7, 8, 6, 5, -5, 1, 3],
  ![-3, -3, -4, -5, 0, -2, 2, -1, 0],
  ![12, 9, 8, 7, 9, -2, 5, 5, 3],
  ![-15, -24, -17, -25, -9, -1, -8, -8, -9],
  ![-12, -12, -4, -8, 0, 4, -4, -4, 0]]
def D23 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 2, 3, 1, 0, 1, 1, 1],
  ![2, 2, 2, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, -1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, 0, -1, -1, -1],
  ![-3, -3, -1, -2, -1, 1, -1, -1, -1],
  ![3, 3, 2, 3, 2, 1, 0, 1, 1],
  ![1, 0, 1, 1, 1, 1, -1, 0, 0],
  ![-6, -3, -6, -3, -3, 0, -3, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * jet (dilate e 11) (w i) (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem diamond23 : ∀ i k, jet (dilate e ((23 : ℕ) : ZMod 42)) (w i) (degrees k) =
    ∑ j, D23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (D23 * A23 * A23).trace = 208 := by decide +kernel

def A29 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-3, -3, 1, -4, 0, -1, 1, 1, -2],
  ![-3, -9, -5, -6, -2, 1, -3, -3, -2],
  ![9, 9, 3, 12, 6, 3, -3, 3, 4],
  ![-9, -3, -7, -6, -4, -1, -3, -3, 0],
  ![-6, -6, -8, -10, -6, -4, 4, -2, -2],
  ![-3, -3, 3, -2, -2, -1, -1, -1, -2],
  ![-21, -15, -13, -14, -12, 1, -7, -7, -4],
  ![39, 39, 37, 38, 18, -1, 19, 13, 10],
  ![0, 0, 0, 0, 0, 0, 0, 0, -2]]
def D29 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 2, 3, 1, 0, 1, 1, 1],
  ![2, 2, 2, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, -1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, 0, -1, -1, -1],
  ![-3, -3, -1, -2, -1, 1, -1, -1, -1],
  ![3, 3, 2, 3, 2, 1, 0, 1, 1],
  ![1, 0, 1, 1, 1, 1, -1, 0, 0],
  ![-6, -3, -6, -3, -3, 0, -3, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * jet (dilate e 29) (w i) (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem diamond29 : ∀ i k, jet (dilate e ((29 : ℕ) : ZMod 42)) (w i) (degrees k) =
    ∑ j, D29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (D29 * A29 * A29).trace = 228 := by decide +kernel

def A31 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![-5, -3, -3, -4, -2, -1, -1, -1, -1],
  ![5, 3, 3, 4, 2, 1, 1, 1, 1],
  ![0, 0, -2, 2, 0, 2, -2, 0, 1],
  ![-5, -3, -3, -4, -2, -1, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, -2, 0, -2, 2, 0, -1],
  ![-5, -3, -3, -4, -2, -1, -1, -1, -1],
  ![15, 9, 13, 8, 6, -1, 7, 3, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
def D31 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 2, 3, 1, 0, 1, 1, 1],
  ![2, 2, 2, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, -1, 1, 0, 0],
  ![-2, -3, -2, -2, -1, 0, -1, -1, -1],
  ![-3, -3, -1, -2, -1, 1, -1, -1, -1],
  ![3, 3, 2, 3, 2, 1, 0, 1, 1],
  ![1, 0, 1, 1, 1, 1, -1, 0, 0],
  ![-6, -3, -6, -3, -3, 0, -3, -2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * jet (dilate e 19) (w i) (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem diamond31 : ∀ i k, jet (dilate e ((31 : ℕ) : ZMod 42)) (w i) (degrees k) =
    ∑ j, D31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (D31 * A31 * A31).trace = 32 := by decide +kernel

def A37 : Matrix (Fin 9) (Fin 9) ℤ :=
  ![![3, 3, 3, 4, 2, 1, 1, 1, 3],
  ![7, 7, 9, 4, 6, 3, 3, 3, 1],
  ![6, 6, 2, 2, 0, -4, 4, 2, 1],
  ![-19, -21, -13, -14, -6, 1, -7, -7, -5],
  ![0, 0, 0, 0, -2, 0, 0, 0, -4],
  ![18, 18, 12, 14, 8, 2, 4, 6, 3],
  ![5, 3, 3, 4, 2, 1, -1, 1, -1],
  ![-15, -9, -13, -8, -6, 1, -7, -5, 1],
  ![24, 24, 8, 16, 0, -8, 8, 8, 6]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * q i (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (A37 * A37).trace = 196 := by decide +kernel

end Paper60.SFScan.T42i2
