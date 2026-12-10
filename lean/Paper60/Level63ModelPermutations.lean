import Paper60.Level63ConePoints
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The 96 words give distinct projective linear automorphisms of the explicit
complex zero locus. -/

namespace Paper60.Level63.CanonicalOrbit.ConePoints

open Matrix CanonicalGenerators
open scoped Matrix MatrixGroups

noncomputable section

abbrev ProjectiveSpace := Projectivization ℂ (Fin 9 → ℂ)

/-- The projective zero locus of the 21 released quadratic equations. -/
def ProjectiveModel :=
  {p : ProjectiveSpace // ∃ (x : Fin 9 → ℂ) (hx : x ≠ 0),
    onCone x ∧ Projectivization.mk ℂ x hx = p}

private theorem row_inverse (A : GL (Fin 9) ℂ) (x : Fin 9 → ℂ) :
    (x ᵥ* (A : Mat ℂ)) ᵥ* (↑A⁻¹ : Mat ℂ) = x := by
  have h : (A : Mat ℂ) * (↑A⁻¹ : Mat ℂ) = 1 := A.val_inv
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

private theorem inverse_row (A : GL (Fin 9) ℂ) (x : Fin 9 → ℂ) :
    (x ᵥ* (↑A⁻¹ : Mat ℂ)) ᵥ* (A : Mat ℂ) = x := by
  have h : (↑A⁻¹ : Mat ℂ) * (A : Mat ℂ) = 1 := A.inv_val
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

private def rowEquiv (A : GL (Fin 9) ℂ) : (Fin 9 → ℂ) ≃ₗ[ℂ] (Fin 9 → ℂ) where
  toLinearMap := (A : Mat ℂ).vecMulLinear
  invFun x := x ᵥ* (↑A⁻¹ : Mat ℂ)
  left_inv := row_inverse A
  right_inv := inverse_row A

private def projectiveMap (A : GL (Fin 9) ℂ) : ProjectiveSpace → ProjectiveSpace :=
  Projectivization.map (rowEquiv A).toLinearMap (rowEquiv A).injective

theorem row_ne_zero (A : GL (Fin 9) ℂ) {x : Fin 9 → ℂ} (hx : x ≠ 0) :
    x ᵥ* (A : Mat ℂ) ≠ 0 := fun h =>
  hx ((rowEquiv A).injective (h.trans (map_zero (rowEquiv A)).symm))

private theorem projectiveMap_mk (A : GL (Fin 9) ℂ) (x : Fin 9 → ℂ) (hx : x ≠ 0) :
    projectiveMap A (Projectivization.mk ℂ x hx) =
      Projectivization.mk ℂ (x ᵥ* (A : Mat ℂ)) (row_ne_zero A hx) := rfl

private theorem inverse_projectiveMap (A : GL (Fin 9) ℂ) (p : ProjectiveSpace) :
    projectiveMap A⁻¹ (projectiveMap A p) = p := by
  induction p using Projectivization.ind with
  | h x hx =>
    rw [projectiveMap_mk, projectiveMap_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨1, by rw [one_smul, row_inverse]⟩

private def modelMap (A : GL (Fin 9) ℂ)
    (h : ∀ x : Fin 9 → ℂ, onCone (x ᵥ* (A : Mat ℂ)) ↔ onCone x) :
    ProjectiveModel → ProjectiveModel := fun p =>
  ⟨projectiveMap A p.1, by
    obtain ⟨x, hx, hc, he⟩ := p.2
    exact ⟨x ᵥ* (A : Mat ℂ), row_ne_zero A hx, (h x).mpr hc,
      (projectiveMap_mk A x hx).symm.trans (congrArg (projectiveMap A) he)⟩⟩

private theorem inverse_stabilizes (i : Fin 96) (x : Fin 9 → ℂ) :
    onCone (x ᵥ* (↑(wordUnit i)⁻¹ : Mat ℂ)) ↔ onCone x := by
  have h := wordUnit_stabilizes i (x ᵥ* (↑(wordUnit i)⁻¹ : Mat ℂ))
  rw [inverse_row] at h
  exact h.symm

/-- The bijection of the explicit projective zero locus induced by the given word. -/
def wordPermutation (i : Fin 96) : Equiv.Perm ProjectiveModel where
  toFun := modelMap (wordUnit i) (wordUnit_stabilizes i)
  invFun := modelMap (wordUnit i)⁻¹ (inverse_stabilizes i)
  left_inv p := Subtype.ext (inverse_projectiveMap (wordUnit i) p.1)
  right_inv p := Subtype.ext (by
    change projectiveMap (wordUnit i) (projectiveMap (wordUnit i)⁻¹ p.1) = p.1
    simpa only [inv_inv] using inverse_projectiveMap (wordUnit i)⁻¹ p.1)

/-- On any nonzero vector on the cone, the permutation is the projectivized
right multiplication by the displayed word matrix. -/
theorem wordPermutation_apply_mk (i : Fin 96) (x : Fin 9 → ℂ) (hx : x ≠ 0)
    (hc : onCone x) :
    (wordPermutation i ⟨Projectivization.mk ℂ x hx, x, hx, hc, rfl⟩).val =
      Projectivization.mk ℂ (x ᵥ* (wordUnit i : Mat ℂ)) (row_ne_zero (wordUnit i) hx) :=
  projectiveMap_mk (wordUnit i) x hx

private theorem basisPoint_ne_zero : (basisPoint : Fin 9 → ℂ) ≠ 0 := by
  intro h
  have he := congrFun h 0
  simp [basisPoint] at he

private theorem twoPoints_ne_zero (a : Fin 2) : twoPoints (pair z) a ≠ 0 := by
  fin_cases a
  · exact basisPoint_ne_zero
  · exact row_ne_zero (complexGenerator 1) basisPoint_ne_zero

/-- All 96 projective linear transformations act differently on the explicit zero locus. -/
theorem wordPermutation_injective : Function.Injective wordPermutation := by
  intro i j h
  apply twoPoints_separate
  intro a
  let x := twoPoints (pair z) a
  have hx : x ≠ 0 := twoPoints_ne_zero a
  let p : ProjectiveModel :=
    ⟨Projectivization.mk ℂ x hx, x, hx, twoPoints_onCone a, rfl⟩
  have he : projectiveMap (wordUnit i) p.1 = projectiveMap (wordUnit j) p.1 :=
    congrArg (fun e : Equiv.Perm ProjectiveModel => (e p).val) h
  change projectiveMap (wordUnit i) (Projectivization.mk ℂ x hx) =
    projectiveMap (wordUnit j) (Projectivization.mk ℂ x hx) at he
  rw [projectiveMap_mk, projectiveMap_mk] at he
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  exact ⟨c, hc.symm⟩

/-- There are at least 96 distinct projective linear automorphisms of this explicit zero locus. -/
def distinctModelPermutations : Fin 96 ↪ Equiv.Perm ProjectiveModel :=
  ⟨wordPermutation, wordPermutation_injective⟩

end
end Paper60.Level63.CanonicalOrbit.ConePoints
