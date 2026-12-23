import SFScanT40i2aData

/-! # T40i2a: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.T40i2a
open Paper60.OggPort.Scan.Mixed

def A3 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, 0, 1, 0, 0],
  ![0, -2, 0, 0, 0],
  ![-8, 0, -7, -4, -3],
  ![6, 0, 3, 2, 2],
  ![8, 0, 7, 4, 3]]
def D3 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -2, -1, -1],
  ![0, 1, 0, 0, 0],
  ![2, 0, 2, 2, 1],
  ![1, 0, 1, 0, 0],
  ![-2, 0, -1, -2, 0]]

theorem hecke3 : ∀ i k, q i (3 * degrees k) +
    (if 3 ∣ degrees k then ((3 : ℕ) : ℤ) * jet (dilate e 27) (w i) (degrees k / 3) else 0) =
      ∑ j, A3 j i * q j (degrees k) := by decide +kernel

theorem diamond3 : ∀ i k, jet (dilate e ((3 : ℕ) : ZMod 40)) (w i) (degrees k) =
    ∑ j, D3 j i * q j (degrees k) := by decide +kernel

theorem traceChecked3 : (D3 * A3 * A3).trace = 16 := by decide +kernel

def A7 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, 0, 0, 0, 1],
  ![0, 2, 0, 0, 0],
  ![8, 0, 7, 4, 3],
  ![-6, 0, -2, -2, -1],
  ![-8, 0, -11, -4, -7]]
def D7 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -2, -1, -1],
  ![0, 1, 0, 0, 0],
  ![2, 0, 2, 2, 1],
  ![1, 0, 1, 0, 0],
  ![-2, 0, -1, -2, 0]]

theorem hecke7 : ∀ i k, q i (7 * degrees k) +
    (if 7 ∣ degrees k then ((7 : ℕ) : ℤ) * jet (dilate e 23) (w i) (degrees k / 7) else 0) =
      ∑ j, A7 j i * q j (degrees k) := by decide +kernel

theorem diamond7 : ∀ i k, jet (dilate e ((7 : ℕ) : ZMod 40)) (w i) (degrees k) =
    ∑ j, D7 j i * q j (degrees k) := by decide +kernel

theorem traceChecked7 : (D7 * A7 * A7).trace = 32 := by decide +kernel

def A11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-6, 0, -5, -2, -3],
  ![0, 0, 0, 0, 0],
  ![4, 0, 2, 4, 2],
  ![2, 0, 1, -2, -1],
  ![-4, 0, 2, -4, 2]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * q i (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (A11 * A11).trace = 48 := by decide +kernel

def A13 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-3, 0, -2, -3, -1],
  ![0, 2, 0, 0, 0],
  ![-10, 0, -5, -2, -3],
  ![15, 0, 11, 7, 6],
  ![10, 0, 3, 2, 1]]
def D13 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -2, -1, -1],
  ![0, 1, 0, 0, 0],
  ![2, 0, 2, 2, 1],
  ![1, 0, 1, 0, 0],
  ![-2, 0, -1, -2, 0]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * jet (dilate e 37) (w i) (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem diamond13 : ∀ i k, jet (dilate e ((13 : ℕ) : ZMod 40)) (w i) (degrees k) =
    ∑ j, D13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (D13 * A13 * A13).trace = 44 := by decide +kernel

def A17 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![3, 0, 4, 3, 1],
  ![0, -6, 0, 0, 0],
  ![-6, 0, -9, -6, -3],
  ![-3, 0, -5, -3, -2],
  ![6, 0, 11, 6, 5]]
def D17 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -2, -1, -1],
  ![0, 1, 0, 0, 0],
  ![2, 0, 2, 2, 1],
  ![1, 0, 1, 0, 0],
  ![-2, 0, -1, -2, 0]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * jet (dilate e 33) (w i) (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem diamond17 : ∀ i k, jet (dilate e ((17 : ℕ) : ZMod 40)) (w i) (degrees k) =
    ∑ j, D17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (D17 * A17 * A17).trace = 76 := by decide +kernel

def A19 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![8, 0, 6, 4, 2],
  ![0, -4, 0, 0, 0],
  ![-8, 0, -8, -8, -4],
  ![-4, 0, -6, 0, -2],
  ![8, 0, 12, 8, 8]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * q i (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (A19 * A19).trace = 80 := by decide +kernel

def A23 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -5, -2, -2],
  ![0, 6, 0, 0, 0],
  ![12, 0, 13, 8, 5],
  ![-4, 0, -1, 0, -2],
  ![-12, 0, -9, -8, -1]]
def D23 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -2, -1, -1],
  ![0, 1, 0, 0, 0],
  ![2, 0, 2, 2, 1],
  ![1, 0, 1, 0, 0],
  ![-2, 0, -1, -2, 0]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * jet (dilate e 7) (w i) (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem diamond23 : ∀ i k, jet (dilate e ((23 : ℕ) : ZMod 40)) (w i) (degrees k) =
    ∑ j, D23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (D23 * A23 * A23).trace = 96 := by decide +kernel

def A29 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-6, 0, -6, -4, -2],
  ![0, 6, 0, 0, 0],
  ![8, 0, 10, 8, 4],
  ![4, 0, 6, 2, 2],
  ![-8, 0, -12, -8, -6]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * q i (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (A29 * A29).trace = 84 := by decide +kernel

def A31 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![2, 0, 5, 2, 3],
  ![0, -4, 0, 0, 0],
  ![-4, 0, -6, -4, -2],
  ![-2, 0, -1, -2, 1],
  ![4, 0, -2, 4, -6]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * q i (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (A31 * A31).trace = 96 := by decide +kernel

def A37 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![1, 0, -2, 1, -1],
  ![0, 2, 0, 0, 0],
  ![14, 0, 11, 6, 5],
  ![-13, 0, -9, -5, -6],
  ![-14, 0, -5, -6, 1]]
def D37 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-2, 0, -2, -1, -1],
  ![0, 1, 0, 0, 0],
  ![2, 0, 2, 2, 1],
  ![1, 0, 1, 0, 0],
  ![-2, 0, -1, -2, 0]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * jet (dilate e 13) (w i) (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem diamond37 : ∀ i k, jet (dilate e ((37 : ℕ) : ZMod 40)) (w i) (degrees k) =
    ∑ j, D37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (D37 * A37 * A37).trace = 76 := by decide +kernel

end Paper60.SFScan.T40i2a
