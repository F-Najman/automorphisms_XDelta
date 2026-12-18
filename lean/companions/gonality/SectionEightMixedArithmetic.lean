import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FinCases

/-! # Finite calculations for mixed Eisenstein products at odd levels

The numerical files use these definitions without loading the analytic
library. The definitions of jet, dilate, beta and convolution reduce to
the corresponding expressions on weight-two forms.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Mixed

variable {N s : ℕ} [NeZero N]
abbrev Pair (N : ℕ) := ZMod N × ZMod N

def beta (i : ZMod N) : ℤ := if i = 0 then 0 else (N : ℤ) - 2 * i.val
def delta (i : ZMod N) (d : ℕ) : ℤ :=
  (if (d : ZMod N) = i then 1 else 0) - (if -(d : ZMod N) = i then 1 else 0)

def fourier (i : ZMod N) (n : ℕ) : ℤ :=
  if n = 0 then beta i else 2 * (N : ℕ) * ∑ d ∈ n.divisors, delta i d

def productCoeff (e : Pair N) (n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (n+1), fourier e.1 r * fourier e.2 (n-r)

def jet (e : Fin s → Pair N) (w : Fin s → ℤ) (n : ℕ) : ℤ :=
  ∑ t, w t * productCoeff (e t) n

def dilate (e : Fin s → Pair N) (u : ZMod N) : Fin s → Pair N :=
  fun t => ((e t).1 * u, (e t).2 * u)

def offset (k : ZMod N) : ℤ := if k = 0 then N else 2 * (k.val : ℤ)
def poly (i k : ZMod N) : ℤ := offset (k * i⁻¹) - N
def conv (f g : ZMod N → ℤ) (u : ZMod N) : ℤ := ∑ k, f k * g (u - k)


/-- For j of gcd p with N, lift j/p modulo N/p to a unit. The fiber
equation below is checked for each level, including the case of a unit j. -/
def fiberCoeff (p : ℕ) (j k : ZMod N) : ℤ :=
  if j * j⁻¹ = 1 then poly j k
  else if k * (↑(N / p) : ZMod N) = 0 then
    let x := j.val / p
    poly (if x % p = 0 then x + N / p else x : ℕ) k
  else 0

def shift (r a : ℕ) [NeZero s] (j : Fin s) : Fin s :=
  ⟨(j.val / r * r + (j.val + a) % r) % s, Nat.mod_lt _ (NeZero.pos _)⟩

end Paper60.OggPort.Scan.Mixed
