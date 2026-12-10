/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.FunctionField.Differential.Comparison
import Paper60.NextCountsWork.TC.PlaneGenus
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import Paper60.NextCountsWork.TC.NatAntidiagonal

/-!
# The canonical divisor and the regular differentials of a smooth plane curve

Copy of `TauCeti.FieldTheory.FunctionField.PlaneCurve.RegularDifferential` (TauCeti rev
`0f7badd`), which has no `.olean` in the resolved package. Proofs are verbatim; docstrings were
dropped. Do not import together with the original.
-/

open Polynomial

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem finrank_span_pow_mul_pow_eq_genus {x y : F} {n : ℕ}
    (hli : LinearIndepOn k (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) {p | p.1 + p.2 + 3 ≤ n})
    (hn : 1 ≤ n) (h2 : 2 * (genus k F : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2)) :
    Module.finrank k (Submodule.span k
      ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 + 3 ≤ n})) = genus k F := by
  classical
  set S := (Finset.range (n - 2)).biUnion Finset.antidiagonal
  have hS : (S : Set (ℕ × ℕ)) = {p | p.1 + p.2 + 3 ≤ n} := by
    ext p
    simp only [S, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
      Finset.mem_coe, Finset.mem_antidiagonal, Set.mem_ofPred_eq, exists_prop, exists_eq_right']
    omega
  rw [← hS] at hli ⊢
  rw [Set.image_eq_range, finrank_span_eq_card hli]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  have hc : 2 * S.card = (n - 2) * (n - 2 + 1) :=
    Finset.Nat.two_mul_card_biUnion_range_antidiagonal (n - 2)
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    rw [hn1] at h2 hc
    norm_num at h2 hc
    simp [hc, h2]
  · zify [hn2] at hc
    zify
    linarith

theorem riemannRochSpace_eq_span_pow_mul_pow_of_divisorClass_eq_canonicalClass
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hD : (Place.orderSystem hF).divisorClass D = canonicalClass hF hex) {x y : F} {n : ℕ}
    (hli : LinearIndepOn k (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) {p | p.1 + p.2 + 3 ≤ n})
    (hn : 1 ≤ n) (h2 : 2 * (genus k F : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2))
    (hle : Submodule.span k ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 + 3 ≤ n}) ≤
      riemannRochSpace D) :
    riemannRochSpace D =
      Submodule.span k ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 + 3 ≤ n}) := by
  have := finiteDimensional_riemannRochSpace hF D
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_pow_mul_pow_eq_genus hli hn h2, ← Divisor.dim_def,
    (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex hD).dim_eq hF hex]

variable [Algebra (RatFunc k) F]

theorem mem_riemannRochSpace_poles_of_aeval_eq_zero (hF : IsFunctionField k F)
    {g : MvPolynomial (Fin 2) k} (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1) {y : F}
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) :
    y ∈ riemannRochSpace (Divisor.poles hF (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) := by
  set x := algebraMap (RatFunc k) F RatFunc.X with hxd
  have hx : x ≠ 0 := by simp [x, RatFunc.X_ne_zero]
  rcases eq_or_ne y 0 with rfl | hy0
  · exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord hy0]
  intro P
  simp only [Divisor.coeff_poles, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, ← hxd]
  by_cases hP : 0 ≤ P.ord x
  · have h := P.mem_integers_of_aeval_eq_zero (Bivariate.monic_equivMvPolynomial_symm le_rfl hlead)
      hy (P.mem_integers_iff_ord_nonneg.mpr hP)
    rw [P.mem_integers_iff_ord_nonneg] at h
    omega
  · have hmon := Bivariate.monic_equivMvPolynomial_symm
      (MvPolynomial.totalDegree_inftyChart_le (le_refl g.totalDegree))
      (by rw [MvPolynomial.coeff_single_one_inftyChart le_rfl, hlead])
    have h := P.mem_integers_of_aeval_eq_zero hmon
      (by rw [MvPolynomial.aeval_inftyChart le_rfl hx, hy, mul_zero])
      (P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv]; omega))
    rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hy0 (inv_ne_zero hx), P.ord_inv] at h
    omega

theorem pow_mul_pow_mem_riemannRochSpace_zsmul_poles_of_aeval_eq_zero (hF : IsFunctionField k F)
    {g : MvPolynomial (Fin 2) k} (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1) {y : F}
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) {i j : ℕ} {m : ℤ}
    (h : (i + j : ℤ) ≤ m) :
    algebraMap (RatFunc k) F RatFunc.X ^ i * y ^ j ∈ riemannRochSpace (m • Divisor.poles hF
      (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) := by
  have hmem := mul_mem_riemannRochSpace_add (pow_mem_riemannRochSpace_zsmul_poles hF
    (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) i)
    (pow_mem_riemannRochSpace_zsmul (mem_riemannRochSpace_poles_of_aeval_eq_zero hF hlead hy) j)
  rw [← add_zsmul] at hmem
  exact riemannRochSpace_mono (zsmul_le_zsmul_left (Divisor.poles_nonneg hF _) h) hmem

variable [IsScalarTower k (RatFunc k) F]

variable [Algebra.IsSeparable (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

theorem weilDifferentialDivisor_repartitionDualMul_inv_weilDifferentialCotrace_of_aeval_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {g : MvPolynomial (Fin 2) k}
    (hirr : Irreducible g) (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1)
    (hsm : Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤)
    (hsm' : Ideal.span {g.inftyChart g.totalDegree,
      MvPolynomial.pderiv 0 (g.inftyChart g.totalDegree),
      MvPolynomial.pderiv 1 (g.inftyChart g.totalDegree)} = ⊤)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) {z : Fˣ}
    (hz : (z : F) = MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y]
      (MvPolynomial.pderiv 1 g)) :
    weilDifferentialDivisor hF hex
        (repartitionDualMul_mem_weilDifferentialSpace hF ((z⁻¹ : Fˣ) : F)
          (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
            ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).property)
        (repartitionDualMul_ne_zero hF (Units.ne_zero _)
          (weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF)) =
      ((g.totalDegree : ℤ) - 3) • Divisor.poles hF
        (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  rw [weilDifferentialDivisor_repartitionDualMul hF hex
      (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).property
      (weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF),
    weilDifferentialDivisor_weilDifferentialCotrace_ratFuncWeilDifferential,
    Divisor.different_eq_principal_add_zsmul_poles hF hirr hlead hsm hsm' hgen hy hz,
    Divisor.principal_inv]
  module

theorem divisorClass_sub_three_zsmul_poles_eq_canonicalClass_of_aeval_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {g : MvPolynomial (Fin 2) k}
    (hirr : Irreducible g)
    (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1)
    (hsm : Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤)
    (hsm' : Ideal.span {g.inftyChart g.totalDegree,
      MvPolynomial.pderiv 0 (g.inftyChart g.totalDegree),
      MvPolynomial.pderiv 1 (g.inftyChart g.totalDegree)} = ⊤)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) :
    (Place.orderSystem hF).divisorClass (((g.totalDegree : ℤ) - 3) • Divisor.poles hF
        (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
      canonicalClass hF hex := by
  rw [← weilDifferentialDivisor_repartitionDualMul_inv_weilDifferentialCotrace_of_aeval_eq_zero hF
    hex hirr hlead hsm hsm' hgen hy (z := Units.mk0 _ (aeval_pderiv_one_ne_zero_of_aeval_eq_zero
      hirr (Bivariate.monic_equivMvPolynomial_symm le_rfl hlead) hy)) rfl]
  exact divisorClass_weilDifferentialDivisor hF hex _ _

theorem riemannRochSpace_sub_three_zsmul_poles_eq_span_of_aeval_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {g : MvPolynomial (Fin 2) k}
    (hirr : Irreducible g)
    (hlead : g.coeff (Finsupp.single 1 g.totalDegree) = 1)
    (hsm : Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤)
    (hsm' : Ideal.span {g.inftyChart g.totalDegree,
      MvPolynomial.pderiv 0 (g.inftyChart g.totalDegree),
      MvPolynomial.pderiv 1 (g.inftyChart g.totalDegree)} = ⊤)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y] g = 0) :
    riemannRochSpace (((g.totalDegree : ℤ) - 3) • Divisor.poles hF
        (Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
      Submodule.span k ((fun p : ℕ × ℕ ↦ algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2) ''
        {p | p.1 + p.2 + 3 ≤ g.totalDegree}) := by
  refine riemannRochSpace_eq_span_pow_mul_pow_of_divisorClass_eq_canonicalClass hF hex
    (divisorClass_sub_three_zsmul_poles_eq_canonicalClass_of_aeval_eq_zero hF hex hirr hlead hsm
      hsm' hgen hy)
    ((linearIndepOn_pow_mul_pow_of_aeval_eq_zero hirr hlead hy).mono fun p hp ↦ by
      simp only [Set.mem_ofPred_eq] at hp ⊢
      omega)
    (MvPolynomial.totalDegree_pos_of_aeval_eq_zero hlead hy)
    (two_mul_genus_eq_of_aeval_eq_zero hex hirr hlead hsm hsm' hgen hy)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact pow_mul_pow_mem_riemannRochSpace_zsmul_poles_of_aeval_eq_zero hF hlead hy
    (by simp only [Set.mem_ofPred_eq] at hp; omega)

end TauCeti
