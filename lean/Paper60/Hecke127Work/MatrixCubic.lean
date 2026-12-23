import Paper60.Level63HeckeAt127Matrix

/-! # The cubic relation for the integral Hecke matrix at 127

The characteristic polynomial X³(X − 8)²(X + 16)⁴ has repeated roots, so Cayley–Hamilton only
gives a relation of degree nine. The integral matrix is diagonalizable, and the kernel checks
the minimal relation directly. -/

namespace Paper60.Level63.HeckeAt127

open Matrix

/-- The integral Fourier coefficient matrix satisfies A(A − 8)(A + 16) = 0. -/
theorem heckeMatrix_cubic : heckeMatrix * (heckeMatrix - 8) * (heckeMatrix + 16) = 0 := by
  have h : ∀ i j, (heckeMatrix * (heckeMatrix - 8) * (heckeMatrix + 16)) i j = 0 := by
    decide +kernel
  exact Matrix.ext h

end Paper60.Level63.HeckeAt127
