import Paper60.CMBridgeWork.RibetModulus

/-! # The CM field inside the chosen algebraic closure of ℚ

Realize the quadratic field with its given discriminant and a square root
whose stabilizer in the field's Galois group is trivial. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField TauCeti

local instance (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] :
    NumberField F := NumberField.of_module_finite ℚ F

theorem exists_quadratic_subfield {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {D : ℕ} (hD : NumberField.discr K = -(D : ℤ)) :
    ∃ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ F)
      (_ : IsGalois ℚ F), NumberField.discr F = -(D : ℤ) ∧
        ∃ z : F, z ^ 2 = ((-(D : ℤ)) : F) ∧ ∀ t : F ≃ₐ[ℚ] F, t z = z → t = 1 := by
  let i := IsAlgClosed.lift (R := ℚ) (S := K) (M := AlgebraicClosure ℚ)
  let F := i.fieldRange
  let e : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField i
  have hF : Module.finrank ℚ F = 2 := e.toLinearEquiv.finrank_eq.symm.trans hK
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hF⟩
  have hd : NumberField.discr F = -(D : ℤ) :=
    (NumberField.discr_eq_discr_of_algEquiv K e).symm.trans hD
  refine ⟨F,inferInstance,inferInstance,hd,?_⟩
  obtain ⟨a⟩ := Multiquadratic.nonempty_algEquiv_quadraticAlgebra_discr hF
  refine ⟨a.symm QuadraticAlgebra.omega, ?_, ?_⟩
  · rw [← map_pow, pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_zero, zero_mul, add_zero, map_intCast, hd]
    rw [Int.cast_neg]
  · intro t ht
    have hh : t.toAlgHom.comp a.symm.toAlgHom = a.symm.toAlgHom := by
      exact QuadraticAlgebra.algHom_ext ht
    apply AlgEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := a.symm.surjective x
    exact DFunLike.congr_fun hh y

end Paper60.CMBridgeWork.IdealCharacters
