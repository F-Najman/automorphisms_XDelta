/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.Separable.SimpleRoot

/-!
# The function field of a plane curve

Copy of `TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic` (TauCeti rev `0f7badd`), which has
no `.olean` in the resolved package. Proofs are verbatim; docstrings were shortened. Do not import
together with the original.
-/

open Polynomial

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem isFunctionField_of_aeval_eq_zero {g : MvPolynomial (Fin 2) k} (hg : g ≠ 0)
    {x y : F} (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤)
    (h : MvPolynomial.aeval ![x, y] g = 0) : IsFunctionField k F := by
  set q := (Polynomial.Bivariate.equivMvPolynomial k).symm g
  have hq : q ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hg
  set x' := IntermediateField.AdjoinSimple.gen k x
  have hx' : Transcendental k x' :=
    (transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).mp
      (by rwa [IntermediateField.AdjoinSimple.algebraMap_gen])
  let _ : Algebra k[X] k⟮x⟯ := (Polynomial.aeval x').toRingHom.toAlgebra
  have : IsScalarTower k k[X] k⟮x⟯ := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have hy : IsAlgebraic k⟮x⟯ y := by
    refine ⟨q.map (algebraMap k[X] k⟮x⟯),
      (Polynomial.map_ne_zero_iff (transcendental_iff_injective.mp hx')).mpr hq, ?_⟩
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, AlgEquiv.apply_symm_apply]
    convert h using 2
    ext i
    fin_cases i <;> simp [RingHom.algebraMap_toAlgebra, x']
  have htop : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  have := IntermediateField.adjoin.finiteDimensional hy.isIntegral
  have : FiniteDimensional k⟮x⟯ F := ((IntermediateField.equivOfEq htop).trans
    IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  exact hx.isFunctionField_adjoin.finite_extension

section RatFunc

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

theorem finiteDimensional_and_isSeparable_of_aeval_pderiv_one_ne_zero
    {g : MvPolynomial (Fin 2) k} {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0)
    (hd : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] (MvPolynomial.pderiv 1 g) ≠
      0) :
    FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F := by
  set q := ((Bivariate.equivMvPolynomial k).symm g).map (algebraMap k[X] (RatFunc k))
  have hq : aeval y q = 0 := by
    rw [Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      AlgEquiv.apply_symm_apply, hy]
  have hq' : aeval y (derivative q) ≠ 0 := by
    rwa [derivative_map, Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      ← Bivariate.pderiv_one_equivMvPolynomial, AlgEquiv.apply_symm_apply]
  exact finiteDimensional_and_isSeparable_of_aeval_derivative_ne_zero hgen hq hq'

end RatFunc

end TauCeti
