/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Paper60.NextCountsWork.TC.DifferentPlane
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-!
# The genus of a smooth plane curve

Copy of `TauCeti.FieldTheory.FunctionField.PlaneCurve.Genus` (TauCeti rev `0f7badd`), which has
no `.olean` in the resolved package. Proofs are verbatim; docstrings were dropped. Do not import
together with the original.
-/

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]

theorem two_mul_genus_eq_of_aeval_eq_zero (hex : IsIntegrallyClosedIn k F)
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1)
    (hsm : Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤)
    (hsm' : Ideal.span {g.inftyChart g.totalDegree,
      MvPolynomial.pderiv 0 (g.inftyChart g.totalDegree),
      MvPolynomial.pderiv 1 (g.inftyChart g.totalDegree)} = ⊤)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) :
    2 * (genus k F : ℤ) = ((g.totalDegree : ℤ) - 1) * ((g.totalDegree : ℤ) - 2) := by
  have : FiniteDimensional (RatFunc k) F := FiniteDimensional.of_finrank_pos (by
    rw [finrank_ratFunc_eq_totalDegree_of_aeval_eq_zero hirr hlead hgen hy]
    exact MvPolynomial.totalDegree_pos_of_aeval_eq_zero hlead hy)
  have h := hurwitz_genus_formula_ratFunc (F := F) hex
  rw [Divisor.degree_different_eq_totalDegree_mul hirr hlead hsm hsm' hgen hy,
    finrank_ratFunc_eq_totalDegree_of_aeval_eq_zero hirr hlead hgen hy] at h
  linear_combination h

theorem genus_eq_of_aeval_eq_zero (hex : IsIntegrallyClosedIn k F)
    {g : MvPolynomial (Fin 2) k} (hirr : Irreducible g)
    (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1)
    (hsm : Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤)
    (hsm' : Ideal.span {g.inftyChart g.totalDegree,
      MvPolynomial.pderiv 0 (g.inftyChart g.totalDegree),
      MvPolynomial.pderiv 1 (g.inftyChart g.totalDegree)} = ⊤)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) :
    genus k F = (g.totalDegree - 1) * (g.totalDegree - 2) / 2 := by
  have hn : 1 ≤ g.totalDegree := MvPolynomial.totalDegree_pos_of_aeval_eq_zero hlead hy
  have h := two_mul_genus_eq_of_aeval_eq_zero hex hirr hlead hsm hsm' hgen hy
  rcases Nat.lt_or_ge g.totalDegree 2 with h2 | h2
  · rw [show g.totalDegree = 1 by omega] at h ⊢
    norm_num at h ⊢
    exact_mod_cast h
  · have h' : 2 * genus k F = (g.totalDegree - 1) * (g.totalDegree - 2) := by
      zify [hn, h2]
      exact h
    omega

end TauCeti
