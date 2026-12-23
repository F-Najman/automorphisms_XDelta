import Paper60.Row30.Net

/-! # The net of quadrics through the canonical model of X₀(56)

In the basis `y₀ = 56a`, `y₁ = 56b`, `y₂ = f(τ) + f(2τ)`, `y₃ = 4f(4τ) + f(2τ)`, `y₄ = f(2τ)`
of `S₂(Γ₀(56))`, with `f = 14a`, the canonical model is cut out by
`y₀² − y₁² + 4y₄²` and `y₁² − y₂² − y₃² − 7y₄² ∓ 2(y₁y₄ − y₂y₃)`. The symmetric matrices
`H₁, H₂, H₃` satisfy `xᵀ Hᵢ x = qᵢ`. In these parameters the discriminant of the net is
`−4 s₀ s₁ s₂ (4s₀² + 8s₁² + 8s₂² − 11s₀s₁ − 11s₀s₂ + 12s₁s₂)`: three coordinate lines and a
conic. -/

namespace Paper60.OpusBases.X56
open Matrix

abbrev M5 := Paper60.Row30.M5
abbrev M3 := Paper60.Row30.M3
abbrev V3 := Paper60.Row30.V3

def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  x 0 ^ 2 - x 1 ^ 2 + 4 * x 4 ^ 2 = 0 ∧
  x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 - 7 * x 4 ^ 2 - 2 * x 1 * x 4 + 2 * x 2 * x 3 = 0 ∧
  x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 - 7 * x 4 ^ 2 + 2 * x 1 * x 4 - 2 * x 2 * x 3 = 0

def H₁ : M5 :=
  !![1,0,0,0,0; 0,-1,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,4]

def H₂ : M5 :=
  !![0,0,0,0,0; 0,1,0,0,-1; 0,0,-1,1,0; 0,0,1,-1,0; 0,-1,0,0,-7]

def H₃ : M5 :=
  !![0,0,0,0,0; 0,1,0,0,1; 0,0,-1,-1,0; 0,0,-1,-1,0; 0,1,0,0,-7]

def net (t : V3) : M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

/-- The twelve monomials kept after eliminating `y₀²`, `y₁y₄` and `y₂²`. -/
def pairs : Fin 12 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3),(3,4),(4,4)]

end Paper60.OpusBases.X56
