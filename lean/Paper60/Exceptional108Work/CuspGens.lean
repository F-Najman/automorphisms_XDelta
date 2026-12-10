import Paper60.Exceptional108Work.Quadrics
import Mathlib

/-! # Harrison's Lemma 4.3: the four generators of `B₀(108)` acting on the canonical model

On the points `x = (e₁(P),…,e₁₀(P))` of the canonical model, an automorphism with matrix `M`
(`u* eᵢ = Σⱼ Mⱼᵢ eⱼ`) acts by `x ↦ Mᵀ x`.  Since we only use these as projective maps we have
cleared denominators: `gS2` is `2·S₂`, and `gS3` is `4·S₃` (with `ζ = (-1+z)/2`), so that all
entries lie in `ℤ[z]`, `z² = -3` (`ℤ√(-3)`). -/

namespace Paper60.Exceptional108

section Gens

variable {R : Type*} [CommRing R]

def gw4 (x : Fin 10 → R) : Fin 10 → R :=
  ![x 0, -x 1, x 2, -x 3, x 4, x 5, -x 6, -x 7, -x 8, -x 9]

def gw27 (x : Fin 10 → R) : Fin 10 → R :=
  ![x 0, x 1, -x 2, -x 3, -x 4, -x 5, x 6, x 7, -x 8, -x 9]

/-- `2 · S₂`. -/
def gS2 (x : Fin 10 → R) : Fin 10 → R :=
  ![-x 0 - x 1, -3 * x 0 + x 1, -x 2 - x 3, -3 * x 2 + x 3, -x 4 - x 8, 2 * x 5, -2 * x 6,
    -2 * x 7, -3 * x 4 + x 8, -2 * x 9]

/-- `4 · S₃`, with `z = √-3`, `2ζ = -1 + z`. -/
def gS3 (z : R) (x : Fin 10 → R) : Fin 10 → R :=
  ![2 * (-x 0 + z * x 2), 2 * (-x 1 + z * x 3), 2 * (z * x 0 - x 2), 2 * (z * x 1 - x 3),
    2 * (-1 + z) * x 4, 2 * (-1 - z) * x 5, (1 + z) * x 6 - (3 - z) * x 9,
    2 * (-1 + z) * x 7, 2 * (-1 + z) * x 8, -(3 - z) * x 6 + (1 + z) * x 9]

/-- Proportionality of vectors, in a form that is decidable over `ℤ[z]`. -/
def Proj (v w : Fin 10 → R) : Prop := ∀ i j, v i * w j = v j * w i

/-- Harrison's point of the cusp `∞`. -/
def cuspInfty : Fin 10 → R := ![1, 1, 1, 1, 1, 0, 1, 1, 1, 1]

end Gens

end Paper60.Exceptional108
