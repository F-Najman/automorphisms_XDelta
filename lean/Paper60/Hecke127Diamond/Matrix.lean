import Paper60.Level63HeckeAt127Matrix
import Paper60.Level63CanonicalDiamond

namespace Paper60.Level63.Hecke127Diamond
open HeckeAt127 CanonicalOrbit

theorem diamond_as_hecke_square :
    (24576 : ℤ) • (1 - diamondIntegral) =
      (heckeMatrix * heckeMatrix) *
        (heckeMatrix * heckeMatrix - (64 : ℤ) • 1) := by
  have check : ∀ i j : Fin 9,
      ((24576 : ℤ) • (1 - diamondIntegral)) i j =
        ((heckeMatrix * heckeMatrix) *
          (heckeMatrix * heckeMatrix - (64 : ℤ) • 1)) i j := by
    decide +kernel
  exact Matrix.ext check

#print axioms diamond_as_hecke_square
end Paper60.Level63.Hecke127Diamond
