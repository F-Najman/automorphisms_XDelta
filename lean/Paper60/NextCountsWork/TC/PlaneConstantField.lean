/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.FunctionField.ConstantField
import Paper60.NextCountsWork.TC.Bivariate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# The constant field of a plane curve

Copy of `TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField` (TauCeti rev `0f7badd`),
which has no `.olean` in the resolved package. Proofs are verbatim; docstrings were shortened. Do
not import together with the original.
-/

open MvPolynomial
open scoped IntermediateField TensorProduct

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem ker_aeval_eq_span_singleton_of_irreducible {φ : MvPolynomial (Fin 2) k}
    (hφ : Irreducible φ) {x y : F} (hx : Transcendental k x) (h : aeval ![x, y] φ = 0) :
    RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) k →ₐ[k] F) = Ideal.span {φ} := by
  refine le_antisymm (fun ψ hψ ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [RingHom.mem_ker] at hψ
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  set e := Polynomial.Bivariate.equivMvPolynomial k
  have hφ' : Irreducible (e.symm φ) := (MulEquiv.irreducible_iff e).mp (by simpa using hφ)
  have hev (χ : MvPolynomial (Fin 2) k) :
      Polynomial.aeval y ((e.symm χ).map (algebraMap (Polynomial k) (RatFunc k))) =
        aeval ![x, y] χ := by
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      algebraMap_ratFuncAlgebraOfTranscendental_X, AlgEquiv.apply_symm_apply]
  have hdeg : (e.symm φ).natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h0
    have h0' := hev φ
    rw [h, ← ha, Polynomial.map_C, Polynomial.aeval_C,
      map_eq_zero_iff _ (algebraMap (RatFunc k) F).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h0'
    exact hφ'.ne_zero (by rw [← ha, h0', map_zero])
  have hprim := hφ'.isPrimitive hdeg
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hφ'
  have hy : IsIntegral (RatFunc k) y := IsAlgebraic.isIntegral ⟨_, hirr.ne_zero, by rw [hev, h]⟩
  have hdvd := ((minpoly.irreducible hy).dvd_symm hirr (minpoly.dvd _ _ (by rw [hev, h]))).trans
    (minpoly.dvd _ _ (by rw [hev, hψ]))
  rw [Ideal.mem_span_singleton, ← map_dvd_iff e.symm]
  exact hprim.dvd_of_fraction_map_dvd_fraction_map hdvd

theorem isDomain_tensorProduct_of_irreducible_map (K : Type*) [Field K] [Algebra k K]
    {φ : MvPolynomial (Fin 2) k} (hφ : Irreducible (φ.map (algebraMap k K))) {x y : F}
    (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤) (h : aeval ![x, y] φ = 0) :
    IsDomain (F ⊗[k] K) := by
  let f : MvPolynomial (Fin 2) k →ₐ[k] F := aeval ![x, y]
  have hrange : f.range = Algebra.adjoin k {x, y} := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons_cons_empty]
  have : IsFractionRing f.range F := .of_field _ _ fun z ↦ by
    obtain ⟨r, hr, s, hs, rfl⟩ :=
      IntermediateField.mem_adjoin_iff_div.mp (hgen ▸ IntermediateField.mem_top : z ∈ k⟮x, y⟯)
    rw [← hrange] at hr hs
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩
  let g := Algebra.TensorProduct.map (AlgHom.id k K) f.rangeRestrict
  have hg : Function.Surjective g :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id f.rangeRestrict_surjective
  have hker : RingHom.ker g = Ideal.span {(1 : K) ⊗ₜ[k] φ} := by
    rw [Algebra.TensorProduct.lTensor_ker _ f.rangeRestrict_surjective, AlgHom.ker_rangeRestrict,
      ker_aeval_eq_span_singleton_of_irreducible (Irreducible.of_map hφ) hx h, Ideal.map_span,
      Set.image_singleton, Algebra.TensorProduct.includeRight_apply]
  have hprime : Prime ((1 : K) ⊗ₜ[k] φ) := by
    rw [← MulEquiv.prime_iff (algebraTensorAlgEquiv k K), algebraTensorAlgEquiv_tmul, one_smul]
    exact hφ.prime
  have : (RingHom.ker g).IsPrime := hker ▸ (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have : IsDomain (K ⊗[k] f.range) :=
    (RingHom.quotientKerEquivOfSurjective hg).toMulEquiv.isDomain_iff.mp
      (Ideal.Quotient.isDomain (RingHom.ker g))
  have : IsDomain (f.range ⊗[k] K) :=
    (Algebra.TensorProduct.comm k K f.range).toMulEquiv.isDomain_iff.mp inferInstance
  exact isDomain_tensorProduct_of_isLocalization (nonZeroDivisors f.range) le_rfl F K

section PlaneEquationCriterion

open Polynomial IntermediateField

open scoped Polynomial.Bivariate in
theorem isIntegrallyClosedIn_of_irreducible_map {L : Type*} [Field L] [Algebra k L]
    [IsAlgClosed L] {x y : F} (hx : Transcendental k x) (hxy : k⟮x, y⟯ = ⊤) {φ : k[X][Y]}
    (hφ : Irreducible (φ.map (mapRingHom (algebraMap k L)))) (h : aevalAeval x y φ = 0) :
    IsIntegrallyClosedIn k F := by
  let e := Bivariate.equivMvPolynomial k
  have hq : Irreducible ((e φ).map (algebraMap k L)) := by
    apply (MulEquiv.irreducible_iff (Bivariate.equivMvPolynomial L).symm).mp
    simpa only [e, Bivariate.equivMvPolynomial_symm_map, AlgEquiv.symm_apply_apply] using hφ
  have heval : MvPolynomial.aeval ![x, y] (e φ) = 0 := by
    rw [← Bivariate.aevalAeval_comp_equivMvPolynomial_symm, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact h
  have := isDomain_tensorProduct_of_irreducible_map L hq hx hxy heval
  exact algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
    (algebraicClosure_eq_bot_of_isDomain_tensorProduct L)

end PlaneEquationCriterion

end TauCeti
