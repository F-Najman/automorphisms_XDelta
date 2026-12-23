import SFScanX0L42Data

/-! # X0L42: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.X0L42
open Paper60.OggPort.Scan.Mixed

def A5 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, 0, 0, 0, 1],
  ![-2, -2, 0, 0, -1],
  ![0, 1, 0, 1, 0],
  ![2, 0, 0, -2, 1],
  ![0, 0, 0, 0, -2]]

theorem hecke5 : ∀ i k, q i (5 * degrees k) +
    (if 5 ∣ degrees k then ((5 : ℕ) : ℤ) * q i (degrees k / 5) else 0) =
      ∑ j, A5 j i * q j (degrees k) := by decide +kernel

theorem traceChecked5 : (A5 * A5).trace = 12 := by decide +kernel

def A11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, -2, 0, -2, 0],
  ![4, 2, 0, -2, 4],
  ![0, 0, 0, 0, -2],
  ![-4, -2, 0, 2, 0],
  ![0, 4, 0, 4, 0]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * q i (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (A11 * A11).trace = 48 := by decide +kernel

def A13 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-4, 2, 0, 2, -3],
  ![2, 0, 0, 2, -1],
  ![0, -3, -4, -3, 2],
  ![-2, 2, 0, 0, -3],
  ![0, -4, 0, -4, 2]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * q i (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (A13 * A13).trace = 76 := by decide +kernel

def A17 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![6, 2, 0, 2, 4],
  ![-12, -4, 0, 2, -8],
  ![0, 4, 6, 4, 2],
  ![12, 2, 0, -4, 4],
  ![0, -4, 0, -4, -2]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * q i (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (A17 * A17).trace = 148 := by decide +kernel

def A19 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![2, -2, 0, -2, 1],
  ![2, 2, 0, -2, 3],
  ![0, 1, 2, 1, -2],
  ![-2, -2, 0, 2, 1],
  ![0, 4, 0, 4, 0]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * q i (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (A19 * A19).trace = 56 := by decide +kernel

def A23 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, 2, 0, 2, -2],
  ![0, 2, 0, 2, -2],
  ![0, -2, 0, -2, 2],
  ![0, 2, 0, 2, -2],
  ![0, -4, 0, -4, 4]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * q i (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (A23 * A23).trace = 64 := by decide +kernel

def A29 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-6, 0, 0, 0, -2],
  ![4, -2, 0, 0, 2],
  ![0, -2, -6, -2, 0],
  ![-4, 0, 0, -2, -2],
  ![0, 0, 0, 0, -2]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * q i (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (A29 * A29).trace = 84 := by decide +kernel

def A31 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-4, 0, 0, 0, -2],
  ![4, 0, 0, 0, 2],
  ![0, -2, -4, -2, 0],
  ![-4, 0, 0, 0, -2],
  ![0, 0, 0, 0, 0]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * q i (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (A31 * A31).trace = 32 := by decide +kernel

def A37 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![2, -4, 0, -4, 2],
  ![4, 2, 0, -4, 6],
  ![0, 2, 2, 2, -4],
  ![-4, -4, 0, 2, 2],
  ![0, 8, 0, 8, -2]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * q i (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (A37 * A37).trace = 180 := by decide +kernel

end Paper60.SFScan.X0L42
