import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FinCases

/-! # Arithmetic for the level-63 Eisenstein certificates

These formulas specialize the definitions in SectionEightEisenstein,
SectionEightEisenUnit and SectionEightEisenForms. Keeping them definitionally
equal allows the finite calculations to run without the analytic imports.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Eisen.Arithmetic63

abbrev Pair := ZMod 63 × ZMod 63

def beta (i : ZMod 63) : ℤ := if i = 0 then 0 else (63 : ℤ) - 2 * i.val
def delta (i : ZMod 63) (d : ℕ) : ℤ :=
  (if (d : ZMod 63) = i then 1 else 0) - (if -(d : ZMod 63) = i then 1 else 0)

def fourier (i : ZMod 63) (n : ℕ) : ℤ :=
  if n = 0 then beta i else 2 * (63 : ℕ) * ∑ d ∈ n.divisors, delta i d

def productCoeff (e : Pair) (n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (n+1), fourier e.1 r * fourier e.2 (n-r)

def jet (e : Fin 144 → Pair) (w : Fin 144 → ℤ) (n : ℕ) : ℤ :=
  ∑ t, w t * productCoeff (e t) n

def dilate (e : Fin 144 → Pair) (u : ZMod 63) : Fin 144 → Pair :=
  fun t => ((e t).1 * u, (e t).2 * u)

def offset (k : ZMod 63) : ℤ := if k = 0 then 63 else 2 * (k.val : ℤ)
def poly (i k : ZMod 63) : ℤ := offset (k * i⁻¹) - 63
def conv (f g : ZMod 63 → ℤ) (u : ZMod 63) : ℤ := ∑ k, f k * g (u - k)

def forward (j : Fin 144) : Fin 144 :=
  ⟨j.val / 6 * 6 + (j.val + 1) % 6, by omega⟩

def prev (j : Fin 144) : Fin 144 :=
  ⟨j.val / 6 * 6 + (j.val + 5) % 6, by omega⟩

theorem cycle : ∀ t, prev (forward t) = t ∧ forward (prev t) = t := by decide +kernel

end Paper60.OggPort.Scan.Eisen.Arithmetic63
