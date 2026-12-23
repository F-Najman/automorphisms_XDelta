import Mathlib

/-! # The three quadratic forms for Table 1 at level 30

The matrices are Hessians, so that xᵀ Hᵢ x is twice the i-th quadric
in the echelon basis of weight-two cusp forms. -/

namespace Paper60.Row30
open Matrix
set_option autoImplicit false

abbrev M5 := Matrix (Fin 5) (Fin 5) ℂ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev V3 := Fin 3 → ℂ

def H₁ : M5 :=
  !![0, 0, 1, 0, 0; 0,-2, 0, 0, 1; 1, 0, 0, 1,-1; 0, 0, 1, 2,-2; 0, 1,-1,-2, 0]

def H₂ : M5 :=
  !![0, 0, 0, 1, 0; 0, 0,-1, 0, 0; 0,-1, 0, 0, 1; 1, 0, 0,-2, 0; 0, 0, 1, 0,-2]

def H₃ : M5 :=
  !![0, 0, 0, 0, 1; 0, 0, 0,-1, 0; 0, 0, 0, 1, 0; 0,-1, 1, 2,-2; 1, 0, 0,-2,-2]

def net (t : V3) : M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

end Paper60.Row30
