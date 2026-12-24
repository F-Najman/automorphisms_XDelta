import SFScanT44i2Data

/-! # T44i2: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T44i2
open Paper60.OggPort.Scan.Mixed

def A3 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![-3, 0, 0, 0, 0, 0, 0, -2],
  ![1, 0, -2, -1, -1, 0, 0, 1],
  ![0, 0, -1, 0, 0, 0, 0, 1],
  ![-6, -5, -4, -4, -2, -2, -2, -2],
  ![6, 4, 4, 4, 2, 0, 1, 2],
  ![1, 0, 0, 0, 1, 0, 0, 0]]
def D3 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, -1],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![-1, 0, -1, 0, -1, 0, 0, 0],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![2, 0, 0, 0, 1, 0, 0, 1],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke3 : ∀ i k, q i (3 * degrees k) +
    (if 3 ∣ degrees k then ((3 : ℕ) : ℤ) * jet (dilate e 15) (w i) (degrees k / 3) else 0) =
      ∑ j, A3 j i * q j (degrees k) := by decide +kernel

theorem diamond3 : ∀ i k, jet (dilate e ((3 : ℕ) : ZMod 44)) (w i) (degrees k) =
    ∑ j, D3 j i * q j (degrees k) := by decide +kernel

theorem traceChecked3 : (D3 * A3 * A3).trace = 16 := by decide +kernel

def A5 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![0, 0, -1, 0, 0, 0, 0, 1],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![-1, 0, 0, 0, -2, 0, 0, -2],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![-2, 0, 0, 0, -2, 0, 0, -1]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * q i (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (A5 * A5).trace = 16 := by decide +kernel

def A7 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, -1, 0, 0, -1, -1, 0, 0],
  ![2, 1, 4, 2, 2, 1, 1, 0],
  ![6, 5, 4, 4, 2, 1, 2, 1],
  ![-9, -4, -6, -6, -3, 0, -2, -3],
  ![1, 1, 0, 0, 1, 1, 0, 2],
  ![-10, -1, -4, -2, -2, -1, -1, -4],
  ![8, -2, 0, 0, 0, -2, -2, 4],
  ![2, 0, 0, 0, 2, 0, 0, 0]]

theorem hecke7 : ∀ i k, q i (7 * degrees k) +
    (if 7 ∣ degrees k then ((7 : ℕ) : ℤ) * q i (degrees k / 7) else 0) =
      ∑ j, A7 j i * q j (degrees k) := by decide +kernel

theorem traceChecked7 : (A7 * A7).trace = 48 := by decide +kernel

def A13 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-4, -5, -4, -4, 0, -1, -2, -2],
  ![1, -2, -2, -4, -1, -2, -2, 1],
  ![0, -3, 0, 0, 0, -3, 0, 2],
  ![12, 8, 8, 8, 4, 4, 2, 4],
  ![4, 5, 4, 4, 0, 1, 2, -2],
  ![3, 2, 10, 4, 5, 2, 2, -1],
  ![-4, 4, -8, 0, -4, 4, 4, 0],
  ![-4, 0, 0, 0, -4, 0, 0, 0]]
def D13 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, -1],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![-1, 0, -1, 0, -1, 0, 0, 0],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![2, 0, 0, 0, 1, 0, 0, 1],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 17) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 44)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 160 := by decide +kernel

def A17 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![4, 5, 4, 4, 0, 1, 2, 1],
  ![-4, 1, 0, 2, 0, 1, 1, -2],
  ![-1, 3, 0, 0, -1, 3, 0, -2],
  ![-9, -8, -6, -6, -3, -4, -2, -3],
  ![-2, -5, -4, -4, 2, -1, -2, 3],
  ![0, -1, -8, -2, -4, -1, -1, 2],
  ![4, -2, 8, 0, 4, -2, -2, 0],
  ![4, 0, 0, 0, 4, 0, 0, 2]]
def D17 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, -1],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![-1, 0, -1, 0, -1, 0, 0, 0],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![2, 0, 0, 0, 1, 0, 0, 1],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * jet (dilate e 13) (w i) (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem diamond17 : ∀ i k, jet (dilate e ((17 : ℕ) : ZMod 44)) (w i) (degrees k) =
    ∑ j, D17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (D17 * A17 * A17).trace = 144 := by decide +kernel

def A19 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-2, 1, 0, 0, -2, 1, 0, -2],
  ![1, 0, -2, 0, -1, 0, 0, 1],
  ![-8, -5, -4, -4, -4, -1, -2, -4],
  ![6, 4, 4, 4, 2, 0, 2, 2],
  ![6, -1, 0, 0, 6, -1, 0, 6],
  ![7, 0, 2, 0, 1, 0, 0, 3],
  ![-8, 0, 0, 0, 0, 0, 0, -4],
  ![4, 0, 0, 0, 4, 0, 0, 4]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * q i (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (A19 * A19).trace = 96 := by decide +kernel

def A23 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, -3, 0, -1, 0, 0, 1],
  ![6, 2, 4, 4, 2, -1, 2, 2],
  ![10, 0, 0, 0, 1, 0, 0, 5],
  ![-9, 0, 2, -1, 1, 0, 0, -5],
  ![-1, 0, 3, 0, -1, 0, 0, -2],
  ![12, 13, 8, 8, 4, 4, 4, 4],
  ![-18, -16, -12, -12, -6, -4, -7, -6],
  ![-1, 0, 0, 0, -1, 0, 0, -2]]
def D23 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, -1],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![-1, 0, -1, 0, -1, 0, 0, 0],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![2, 0, 0, 0, 1, 0, 0, 1],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * jet (dilate e 23) (w i) (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem diamond23 : ∀ i k, jet (dilate e ((23 : ℕ) : ZMod 44)) (w i) (degrees k) =
    ∑ j, D23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (D23 * A23 * A23).trace = 120 := by decide +kernel

def A29 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0]]
def D29 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, -1],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![-1, 0, -1, 0, -1, 0, 0, 0],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![2, 0, 0, 0, 1, 0, 0, 1],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * jet (dilate e 41) (w i) (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem diamond29 : ∀ i k, jet (dilate e ((29 : ℕ) : ZMod 44)) (w i) (degrees k) =
    ∑ j, D29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (D29 * A29 * A29).trace = 0 := by decide +kernel

def A31 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 1, 0, 1, 0, 0, -3],
  ![-12, -4, -8, -8, -4, -3, -4, -4],
  ![-6, 0, 0, 0, -3, 0, 0, -1],
  ![13, 0, 6, 7, 3, 0, 0, 5],
  ![5, 0, -1, 0, 5, 0, 0, 2],
  ![6, -1, 4, 4, 2, 2, 2, 2],
  ![6, 12, 4, 4, 2, 8, 9, 2],
  ![-1, 0, 0, 0, -1, 0, 0, 6]]
def D31 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 0, 0, 0, 0, 0, 0, -1],
  ![-3, -2, -2, -2, -1, -1, -1, -1],
  ![-1, 0, -1, 0, -1, 0, 0, 0],
  ![3, 0, 2, 1, 1, 0, 0, 1],
  ![2, 0, 0, 0, 1, 0, 0, 1],
  ![3, 1, 2, 2, 1, 0, 1, 1],
  ![0, 2, 0, 0, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * jet (dilate e 27) (w i) (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem diamond31 : ∀ i k, jet (dilate e ((31 : ℕ) : ZMod 44)) (w i) (degrees k) =
    ∑ j, D31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (D31 * A31 * A31).trace = 184 := by decide +kernel

def A37 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![4, 0, 0, 0, 1, 0, 0, 1],
  ![0, 3, 0, 0, 0, 0, 0, 0],
  ![1, 0, 3, 0, 1, 0, 0, 1],
  ![0, 0, 0, 3, 0, 0, 0, 0],
  ![-3, 0, 0, 0, 0, 0, 0, -3],
  ![0, 0, 0, 0, 0, 3, 0, 0],
  ![0, 0, 0, 0, 0, 0, 3, 0],
  ![-2, 0, 0, 0, -2, 0, 0, 1]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * q i (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (A37 * A37).trace = 64 := by decide +kernel

end Paper60.SFScan.T44i2
