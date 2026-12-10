import Paper60.Level63CanonicalGroup
import Paper60.Level63CanonicalStabilizer
import Paper60.Level63UpstairsEquations

/-! The 96 distinct characteristic-zero words stabilize the common zero locus of the
equations of the explicit level-63 canonical model. -/

namespace Paper60.Level63.CanonicalOrbit

open Matrix CanonicalGenerators
open scoped Matrix MatrixGroups

noncomputable section

private theorem complexGenerator_stabilizes (a : Fin 2) (x : Fin 9 → ℂ) :
    onCone (x ᵥ* (complexGenerator a : Mat ℂ)) ↔ onCone x := by
  apply onCone_mul_iff_of_transports
  intro q
  fin_cases a
  · exact mem_formSpan_of_certificate _ _ (gen₁_transport z z_rootEquation q)
  · exact mem_formSpan_of_certificate _ _ (gen₂_transport z z_rootEquation q)

private theorem list_stabilizes (w : List (Fin 2)) (x : Fin 9 → ℂ) :
    onCone (x ᵥ* ((w.map complexGenerator).prod : Mat ℂ)) ↔ onCone x := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, ← Matrix.vecMul_vecMul]
    exact (ih _).trans (complexGenerator_stabilizes a x)

/-- Every one of the distinct projective words stabilizes the common zero locus. -/
theorem wordUnit_stabilizes (i : Fin 96) (x : Fin 9 → ℂ) :
    onCone (x ᵥ* (wordUnit i : Mat ℂ)) ↔ onCone x :=
  list_stabilizes (word i) x

/-- A projective transformation admits a representative stabilizing the common zero locus. -/
def StabilizesCone (g : PGL(9, ℂ)) : Prop :=
  ∃ A : GL (Fin 9) ℂ, ProjGenLinGroup.mk A = g ∧
    ∀ x : Fin 9 → ℂ, onCone (x ᵥ* (A : Mat ℂ)) ↔ onCone x

/-- The projective transformations stabilizing the equations contain 96 distinct elements. -/
def distinctConeTransformations : Fin 96 ↪ {g : PGL(9, ℂ) // StabilizesCone g} where
  toFun i := ⟨ProjGenLinGroup.mk (wordUnit i), wordUnit i, rfl, wordUnit_stabilizes i⟩
  inj' := fun _ _ h => projectiveWords_injective (congrArg Subtype.val h)

end
end Paper60.Level63.CanonicalOrbit
