import SFScanX0L35Data

/-! # X0L35: matrices of `T_ℓ` and `⟨ℓ⟩⁻¹` at the good primes `ℓ ≤ 37`, checked at the pivot degrees
(s1, generated; see `SFScanTrace.eisen_fullTrace`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.SFScan.X0L35
open Paper60.OggPort.Scan.Mixed

def A2 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 1, 0],
  ![2, -3, -2],
  ![-2, 2, 2]]

theorem hecke2 : ∀ i k, q i (2 * degrees k) +
    (if 2 ∣ degrees k then ((2 : ℕ) : ℤ) * q i (degrees k / 2) else 0) =
      ∑ j, A2 j i * q j (degrees k) := by decide +kernel

theorem traceChecked2 : (A2 * A2).trace = 9 := by decide +kernel

def A3 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 0, 1],
  ![-2, 2, 2],
  ![3, -1, -2]]

theorem hecke3 : ∀ i k, q i (3 * degrees k) +
    (if 3 ∣ degrees k then ((3 : ℕ) : ℤ) * q i (degrees k / 3) else 0) =
      ∑ j, A3 j i * q j (degrees k) := by decide +kernel

theorem traceChecked3 : (A3 * A3).trace = 10 := by decide +kernel

def A11 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-1, -1, -2],
  ![2, -2, -2],
  ![-4, 0, 1]]

theorem hecke11 : ∀ i k, q i (11 * degrees k) +
    (if 11 ∣ degrees k then ((11 : ℕ) : ℤ) * q i (degrees k / 11) else 0) =
      ∑ j, A11 j i * q j (degrees k) := by decide +kernel

theorem traceChecked11 : (A11 * A11).trace = 18 := by decide +kernel

def A13 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![4, 2, 1],
  ![2, 0, -2],
  ![-1, 3, 6]]

theorem hecke13 : ∀ i k, q i (13 * degrees k) +
    (if 13 ∣ degrees k then ((13 : ℕ) : ℤ) * q i (degrees k / 13) else 0) =
      ∑ j, A13 j i * q j (degrees k) := by decide +kernel

theorem traceChecked13 : (A13 * A13).trace = 46 := by decide +kernel

def A17 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 2, 3],
  ![-2, 0, 2],
  ![5, 1, -2]]

theorem hecke17 : ∀ i k, q i (17 * degrees k) +
    (if 17 ∣ degrees k then ((17 : ℕ) : ℤ) * q i (degrees k / 17) else 0) =
      ∑ j, A17 j i * q j (degrees k) := by decide +kernel

theorem traceChecked17 : (A17 * A17).trace = 30 := by decide +kernel

def A19 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 4, 2],
  ![4, -8, -4],
  ![-2, 6, 4]]

theorem hecke19 : ∀ i k, q i (19 * degrees k) +
    (if 19 ∣ degrees k then ((19 : ℕ) : ℤ) * q i (degrees k / 19) else 0) =
      ∑ j, A19 j i * q j (degrees k) := by decide +kernel

theorem traceChecked19 : (A19 * A19).trace = 56 := by decide +kernel

def A23 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-4, -4, -2],
  ![-4, 4, 4],
  ![2, -6, -8]]

theorem hecke23 : ∀ i k, q i (23 * degrees k) +
    (if 23 ∣ degrees k then ((23 : ℕ) : ℤ) * q i (degrees k / 23) else 0) =
      ∑ j, A23 j i * q j (degrees k) := by decide +kernel

theorem traceChecked23 : (A23 * A23).trace = 72 := by decide +kernel

def A29 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, -1, 2],
  ![-6, 8, 6],
  ![8, -4, -5]]

theorem hecke29 : ∀ i k, q i (29 * degrees k) +
    (if 29 ∣ degrees k then ((29 : ℕ) : ℤ) * q i (degrees k / 29) else 0) =
      ∑ j, A29 j i * q j (degrees k) := by decide +kernel

theorem traceChecked29 : (A29 * A29).trace = 86 := by decide +kernel

def A31 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-2, -2, -2],
  ![0, 0, 0],
  ![-2, -2, -2]]

theorem hecke31 : ∀ i k, q i (31 * degrees k) +
    (if 31 ∣ degrees k then ((31 : ℕ) : ℤ) * q i (degrees k / 31) else 0) =
      ∑ j, A31 j i * q j (degrees k) := by decide +kernel

theorem traceChecked31 : (A31 * A31).trace = 16 := by decide +kernel

def A37 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![4, -2, -2],
  ![0, 6, 0],
  ![-2, -2, 4]]

theorem hecke37 : ∀ i k, q i (37 * degrees k) +
    (if 37 ∣ degrees k then ((37 : ℕ) : ℤ) * q i (degrees k / 37) else 0) =
      ∑ j, A37 j i * q j (degrees k) := by decide +kernel

theorem traceChecked37 : (A37 * A37).trace = 76 := by decide +kernel

end Paper60.SFScan.X0L35
