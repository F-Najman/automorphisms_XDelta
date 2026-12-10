/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# The Jacobian criterion for hypersurfaces

Copy of `TauCeti.RingTheory.RegularLocalRing.Hypersurface` (TauCeti rev `0f7badd`), which has no
`.olean` in the resolved package. Proofs are verbatim; docstrings were dropped. Do not import
together with the original.
-/

open Ideal IsLocalRing

namespace Ideal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem isRegularLocalRing_localization_of_derivation_notMem {f : A}
    (P : Ideal (A ⧸ span {f})) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.comap (Ideal.Quotient.mk (span {f}))))]
    {D : Derivation R A A} (hD : D f ∉ P.comap (Ideal.Quotient.mk _)) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  set Q := P.comap (Ideal.Quotient.mk (span {f}))
  set B := Localization.AtPrime Q
  have hfm : algebraMap A B f ∈ maximalIdeal B := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    simp [Q, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self f)]
  have :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hfm (D.algebraMap_notMem_maximalIdeal_sq hD)
  have hspan : (span {f}).map (algebraMap A B) = span {algebraMap A B f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hsub : Algebra.algebraMapSubmonoid (A ⧸ span {f}) Q.primeCompl = P.primeCompl := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨fun ⟨_, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have hloc : IsLocalization P.primeCompl (B ⧸ (span {f}).map (algebraMap A B)) :=
    hsub ▸ inferInstance
  exact .of_ringEquiv ((quotientEquivAlgOfEq A hspan).toRingEquiv.symm.trans
    (IsLocalization.algEquiv P.primeCompl _ (Localization.AtPrime P)).toRingEquiv)

end Ideal

namespace MvPolynomial

variable {k : Type*} [Field k]

theorem isDedekindDomain_quotient_span_singleton {f : MvPolynomial (Fin 2) k} (hf : Irreducible f)
    (hsm : span {f, pderiv 0 f, pderiv 1 f} = ⊤) :
    IsDedekindDomain (MvPolynomial (Fin 2) k ⧸ span {f}) := by
  have hprime : (span {f}).IsPrime := (span_singleton_prime hf.ne_zero).mpr hf.prime
  have hdim : ringKrullDim (MvPolynomial (Fin 2) k ⧸ span {f}) + 1 ≤ 2 := by
    simpa [ringKrullDim_eq_zero_of_field] using
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf.ne_zero)
  refine (isDedekindDomain_iff_isDiscreteValuationRing_atPrime).mpr
    ⟨inferInstance, fun P hP _ ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, pderiv i f ∉ P.comap (Ideal.Quotient.mk (span {f})) := by
    by_contra! h
    refine (Ideal.IsPrime.comap (Ideal.Quotient.mk (span {f})) (hK := ‹_›)).ne_top ?_
    rw [eq_top_iff, ← hsm, span_le, Set.insert_subset_iff, Set.pair_subset_iff]
    exact ⟨by simp [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self f)], h 0, h 1⟩
  have := P.isRegularLocalRing_localization_of_derivation_notMem hi
  have hheight : P.height = 1 := by
    have h1 : ((P.height + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((1 + 1 : ℕ∞) : WithBot ℕ∞) := by
      push_cast
      rw [one_add_one_eq_two]
      exact (by gcongr; exact height_le_ringKrullDim_of_isPrime :
        (P.height : WithBot ℕ∞) + 1 ≤ _ + 1).trans hdim
    exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (WithBot.coe_le_coe.mp h1))
      (Order.one_le_iff_ne_zero.mpr (height_eq_zero_iff_eq_bot.not.mpr hP))
  rw [TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one,
    IsLocalization.AtPrime.ringKrullDim_eq_height P, hheight]
  rfl

open scoped Polynomial in
theorem isIntegrallyClosed_adjoin_singleton {S : Type*} [CommRing S] [IsDomain S] [Algebra k[X] S]
    [Module.IsTorsionFree k[X] S] {f : MvPolynomial (Fin 2) k} {y : S}
    (hy : IsIntegral k[X] y) (hf : Polynomial.Bivariate.equivMvPolynomial k (minpoly k[X] y) = f)
    (hsm : span {f, pderiv 0 f, pderiv 1 f} = ⊤) :
    IsIntegrallyClosed (Algebra.adjoin k[X] {y}) := by
  let e₁ : Algebra.adjoin k[X] {y} ≃ₐ[k[X]] k[X][X] ⧸ span {minpoly k[X] y} :=
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k[X] y)).trans
      ((Ideal.quotientKerEquivRange (Polynomial.aeval y)).symm.trans
        (Ideal.quotientEquivAlgOfEq k[X] (minpoly.ker_eval hy)))
  let e₂ : k[X][X] ⧸ span {minpoly k[X] y} ≃+* MvPolynomial (Fin 2) k ⧸ span {f} :=
    Ideal.quotientEquiv _ _ (Polynomial.Bivariate.equivMvPolynomial k).toRingEquiv <| by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun p ↦ span {p}) hf.symm
  have := isDedekindDomain_quotient_span_singleton
    (hf ▸ (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial k)).mpr
      (minpoly.irreducible hy)) hsm
  exact .of_equiv (e₁.toRingEquiv.trans e₂).symm

end MvPolynomial
