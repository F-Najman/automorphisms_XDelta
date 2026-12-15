import Paper60.Row40.RankData
import Paper60.Row40Hecke.Coeff49

/-! # The integral matrix of T₇ on the genus-five curve of row 17

The handoff's starter, with `at49` taken from the certified `Coeff49`. `sample j k` is the
Fourier coefficient at the pivot `secSample k` predicted for T₇ applied to the j-th basis form:
`a(7n)` below degree 49, and `a(49) + 7·sign·a(1)` at the pivot 7. -/

namespace Paper60.Row40Hecke
open Paper60.Row40

/-- The matrix of T₇ in the basis `Row40.etaCuspForm` (columns are images). -/
def t7 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2,0,0,0,0; 0,2,0,0,0; 0,0,-4,0,0; 0,0,0,-1,-1; 0,0,0,5,1]

/-- The eigenvalues of ⟨7⟩ on the basis forms. -/
def signs : Fin 5 → ℤ := ![1,1,1,-1,-1]

def sample (j k : Fin 5) : ℤ :=
  let n := (secSample k).val
  if h : 7 * n < 49 then jet j ⟨7 * n, h⟩
  else at49 j + 7 * signs j * jet j 1

theorem samples : ∀ j k : Fin 5,
    ∑ i, t7 i j * jet i (secSample k) = sample j k := by
  decide +kernel

theorem normalized_square :
    Matrix.diagonal signs * t7 * t7 =
      Matrix.diagonal (![4,4,16,4,4] : Fin 5 → ℤ) := by
  have check : ∀ i j : Fin 5, (Matrix.diagonal signs * t7 * t7) i j =
      Matrix.diagonal (![4,4,16,4,4] : Fin 5 → ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact Matrix.ext check

end Paper60.Row40Hecke
