import SectionEightMixedArithmetic

/-! # Fiber coefficients for several gcds at the same level

Use an invertible lift of j / gcd(j,N) at the levels in the certificates.
The identity with the original fiber sum is checked separately.
-/
set_option autoImplicit false

namespace Paper60.OggPort.Scan.Three
open Mixed

def fiber {N : ℕ} [NeZero N] (j k : ZMod N) : ℤ :=
  if j * j⁻¹ = 1 then poly j k
  else
    let d := j.val.gcd N
    let a := j.val / d
    if k.val % d = 0 then poly (if a.gcd N = 1 then a else a + N / d : ℕ) k
    else 0

end Paper60.OggPort.Scan.Three
