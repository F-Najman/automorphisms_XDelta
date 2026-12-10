import Paper60.Level63CanonicalGroup

/-! The integer matrix of the level-63 diamond in the release's row coordinates. -/
namespace Paper60.Level63.CanonicalOrbit
open Matrix CanonicalGenerators
open scoped MatrixGroups
noncomputable section

def diamondIntegral : Mat ℤ := ![
  ![3, 0, 0, 2, 0, 2, 0, 1, 0],
  ![0, -1, 0, 0, -1, 0, -1, 0, -1],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, -2, 0, -1, 0, -1, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![-2, 0, 0, -1, 0, -2, 0, -1, 0],
  ![0, 0, 0, 0, 1, 0, 1, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, -1]]

def diamondMatrix : Mat ℂ := diamondIntegral.map (Int.castRingHom ℂ)

theorem diamondMatrix_sq : diamondMatrix ^ 2 = 1 := by
  have H : ∀ i j, (diamondIntegral * diamondIntegral) i j = (1 : Mat ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  change ((Int.castRingHom ℂ).mapMatrix diamondIntegral) ^ 2 = 1
  rw [← map_pow, pow_two, Matrix.ext H, map_one]

private def coeffMat (b : Fin 2) (r : Fin 8) : Mat ℤ :=
  fun i j => ![coefficients₁, coefficients₂] b i j r

private theorem commutes_integral (b : Fin 2) (r : Fin 8) :
    diamondIntegral * coeffMat b r = coeffMat b r * diamondIntegral := by
  have checks : ∀ (b : Fin 2) (r : Fin 8) (i j : Fin 9),
      (diamondIntegral * coeffMat b r) i j = (coeffMat b r * diamondIntegral) i j := by
    decide +kernel
  exact Matrix.ext (checks b r)

private theorem pair_expansion (y : ℂ) (b : Fin 2) :
    pair y b = ∑ r : Fin 8, y ^ r.val • (coeffMat b r).map (Int.castRingHom ℂ) := by
  ext i j
  fin_cases b <;> simp [pair, gen₁, gen₂, eval, coeffMat, Matrix.sum_apply, mul_comm]

theorem diamondMatrix_commutes (y : ℂ) (b : Fin 2) : Commute diamondMatrix (pair y b) := by
  rw [pair_expansion]
  apply Commute.sum_right
  intro r _
  apply Commute.smul_right
  exact (Commute.map (show Commute diamondIntegral (coeffMat b r) from
    commutes_integral b r) (Int.castRingHom ℂ).mapMatrix)

theorem diamondMatrix_commutes_word (i : Fin 96) : Commute diamondMatrix (wordUnit i : Mat ℂ) := by
  change Commute diamondMatrix ((Units.coeHom (Mat ℂ)) (((word i).map complexGenerator).prod))
  rw [map_list_prod, List.map_map]
  apply Commute.list_prod_right
  intro A h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  exact diamondMatrix_commutes z b

end
end Paper60.Level63.CanonicalOrbit
