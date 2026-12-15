import Paper60.Row30.Net

/-! # The net of quadrics for Table 1, row 11
The first three coordinates are old and new forms on X₀(33).
The last two are in the nontrivial diamond eigenspace. -/

namespace Paper60.Row33
open Matrix
abbrev M5 := Row30.M5
abbrev M3 := Row30.M3
abbrev V3 := Row30.V3

def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  x 0 ^ 2 + 4 * x 0 * x 1 - 12 * x 1 * x 2 - 9 * x 2 ^ 2 - x 3 ^ 2 +
    10 * x 3 * x 4 + 8 * x 4 ^ 2 = 0 ∧
  2 * x 0 * x 2 + 4 * x 1 * x 2 + 3 * x 2 ^ 2 - 2 * x 3 * x 4 - x 4 ^ 2 = 0 ∧
  2 * x 1 ^ 2 + 4 * x 1 * x 2 + 3 * x 2 ^ 2 - 2 * x 3 * x 4 - x 4 ^ 2 = 0

def H₁ : M5 :=
  !![1,2,0,0,0; 2,0,-6,0,0; 0,-6,-9,0,0; 0,0,0,-1,5; 0,0,0,5,8]

def H₂ : M5 :=
  !![1,2,2,0,0; 2,8,6,0,0; 2,6,9,0,0; 0,0,0,-1,-1; 0,0,0,-1,2]

def H₃ : M5 :=
  !![0,0,1,0,0; 0,-2,0,0,0; 1,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0]

def net (t : V3) : M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

/-- Eliminate the monomials with indices 00, 02, 11. -/
def pairs : Fin 12 → Fin 5 × Fin 5 :=
  ![(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]

end Paper60.Row33
