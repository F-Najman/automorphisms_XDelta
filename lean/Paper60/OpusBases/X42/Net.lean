import Paper60.Row30.Net

/-! # The net of quadrics through the canonical model of X₀(42)

In the Atkin–Lehner eigenbasis `y₀, …, y₄` of `S₂(Γ₀(42))` the canonical model is cut out by
`3y₀² − 7y₁² + y₂² + 3y₄²`, `y₀y₄ − y₁y₂` and `−3y₀² − y₁² + y₂² + 3y₃²`. The symmetric
matrices `H₁, H₂, H₃` satisfy `xᵀ H₁ x = q₁`, `xᵀ H₂ x = 2 q₂`, `xᵀ H₃ x = q₃`. -/

namespace Paper60.OpusBases.X42
open Matrix

abbrev M5 := Paper60.Row30.M5
abbrev M3 := Paper60.Row30.M3
abbrev V3 := Paper60.Row30.V3

def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  3 * x 0 ^ 2 - 7 * x 1 ^ 2 + x 2 ^ 2 + 3 * x 4 ^ 2 = 0 ∧
  x 0 * x 4 - x 1 * x 2 = 0 ∧
  -3 * x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + 3 * x 3 ^ 2 = 0

def H₁ : M5 :=
  !![3,0,0,0,0; 0,-7,0,0,0; 0,0,1,0,0; 0,0,0,0,0; 0,0,0,0,3]

def H₂ : M5 :=
  !![0,0,0,0,1; 0,0,-1,0,0; 0,-1,0,0,0; 0,0,0,0,0; 1,0,0,0,0]

def H₃ : M5 :=
  !![-3,0,0,0,0; 0,-1,0,0,0; 0,0,1,0,0; 0,0,0,3,0; 0,0,0,0,0]

def net (t : V3) : M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

/-- The twelve monomials kept after eliminating `y₄²`, `y₀y₄` and `y₃²`. -/
def pairs : Fin 12 → Fin 5 × Fin 5 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,4)]

end Paper60.OpusBases.X42
