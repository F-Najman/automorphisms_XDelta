import Mathlib

/-! # Normalization of the explicit `Nat` primitives used by kernel-evaluated checkers

The checkers are written with `Nat.add`, `Nat.mul`, `Nat.beq`, … (cheaper for the kernel than
the notation-level instances); `nrm` rewrites them back to the usual notation. -/

namespace Paper60.FullScanWork.Nrm69

theorem add_d (a b : ℕ) : Nat.add a b = a + b := rfl
theorem sub_d (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem mul_d (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem div_d (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mod_d (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem pow_d (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem beq_d (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · have : Nat.beq a b ≠ true := fun h' => h (Nat.beq_eq.mp h')
    simp [h, this]
theorem blt_d (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · simp [h, Nat.blt_eq.mpr h]
  · have : Nat.blt a b ≠ true := fun h' => h (Nat.blt_eq.mp h')
    simp [h, this]
theorem ble_d (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.ble_eq.mpr h]
  · have : Nat.ble a b ≠ true := fun h' => h (Nat.ble_eq.mp h')
    simp [h, this]
theorem cond_d {α : Type*} (b : Bool) (x y : α) : cond b x y = if b = true then x else y := by
  cases b <;> rfl

end Paper60.FullScanWork.Nrm69
