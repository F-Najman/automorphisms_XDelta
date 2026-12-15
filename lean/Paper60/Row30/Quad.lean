import Paper60.Row30.Coordinates

/-! # Evaluation of the quadratic forms in the level-30 net -/

namespace Paper60.Row30
open Matrix
set_option autoImplicit false

/-- Evaluate the homogeneous quadratic form of a Hessian at the given coordinates. -/
def quad {L : Type*} [Field L] [Algebra ℂ L] (A : M5) (x : Fin 5 → L) : L :=
  ∑ i, ∑ j, A i j • (x i * x j)

theorem net_symmetric (t : V3) : (net t).transpose = net t := by
  have h₁ : H₁.transpose = H₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₂ : H₂.transpose = H₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₃ : H₃.transpose = H₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [net, Matrix.transpose_add, Matrix.transpose_smul, h₁, h₂, h₃]

end Paper60.Row30
