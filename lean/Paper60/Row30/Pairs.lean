import Paper60.Row30.Net

namespace Paper60.Row30

/-- The twelve quadratic monomials left after eliminating x₀x₂, x₀x₃, x₀x₄. -/
def pairs : Fin 12 → Fin 5 × Fin 5 :=
  ![(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]

end Paper60.Row30
