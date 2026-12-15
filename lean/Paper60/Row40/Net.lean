import Paper60.Row30.Net

/-! # The three quadratic relations on the level-40 curve

The first three coordinates have trivial diamond character. The last two
have character of conductor five. Their block splits over ℚ(√5).
-/

namespace Paper60.Row40
open Matrix
abbrev M5 := Row30.M5
abbrev M3 := Row30.M3
abbrev V3 := Row30.V3

def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  x 0 ^ 2 + 4 * x 1 ^ 2 - x 2 ^ 2 = 0 ∧
  2 * x 1 ^ 2 - 2 * x 3 * x 4 = 0 ∧
  x 0 ^ 2 + 6 * x 1 ^ 2 - x 3 ^ 2 - 5 * x 4 ^ 2 = 0

def H₁ : M5 :=
  !![1,0,0,0,0; 0,4,0,0,0; 0,0,-1,0,0; 0,0,0,0,0; 0,0,0,0,0]

def H₂ : M5 :=
  !![0,0,0,0,0; 0,2,0,0,0; 0,0,0,0,0; 0,0,0,0,-1; 0,0,0,-1,0]

def H₃ : M5 :=
  !![1,0,0,0,0; 0,6,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,0,0,-5]

def net (t : V3) : M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

/-- Eliminate 22, 33 and 34. -/
def pairs : Fin 12 → Fin 5 × Fin 5 :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),(2,3),(2,4),(4,4)]

end Paper60.Row40
