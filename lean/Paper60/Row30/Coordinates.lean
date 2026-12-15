import Paper60.Row30.Net
import Paper60.Row30.FormsData
import Paper60.SectionEight.ThirtyCovers

/-! Echelon coordinates for the intermediate subgroup at level 30. -/
namespace Paper60.Row30
open Matrix.SpecialLinearGroup SectionEight.ThirtyCovers
open scoped MatrixGroups
noncomputable section

abbrev G30 := (gammaDelta 30 D).map (mapGL ℝ)

def changeMatrix : Fin 5 → Fin 5 → ℤ :=
  ![![12,30,24,-1,0], ![0,6,12,-1,0], ![6,24,24,1,2], ![0,-6,0,-1,0], ![6,18,12,0,2]]

/-- Twelve times the normalized q-echelon basis. -/
def change (f : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  ∑ j, (changeMatrix i j : ℂ) * f j

def quadrics {K : Type*} [CommRing K] (v : Fin 5 → K) : Prop :=
  v 0 * v 2 - v 1 ^ 2 + v 1 * v 4 + v 2 * v 3 - v 2 * v 4 + v 3 ^ 2 - 2 * v 3 * v 4 = 0 ∧
  v 0 * v 3 - v 1 * v 2 + v 2 * v 4 - v 3 ^ 2 - v 4 ^ 2 = 0 ∧
  v 0 * v 4 - v 1 * v 3 + v 2 * v 3 + v 3 ^ 2 - 2 * v 3 * v 4 - v 4 ^ 2 = 0

end
end Paper60.Row30
