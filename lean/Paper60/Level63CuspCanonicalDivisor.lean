import Paper60.Level63CuspPoleDivisor
import Paper60.Level63CanonicalForms
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-! The degree-sixteen pole divisor of the level-63 cusp forms is canonical,
and the nine normalized ratios form a basis of its full section space. -/

namespace Paper60.Level63

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open scoped Manifold

noncomputable section

private abbrev X := Analytic.Curve (gammaDelta 63 delta63)

local instance compactSpaceCanonicalDivisor : CompactSpace X :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance finiteCWTypeCanonicalDivisor : FiniteCWType X :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem canonicalCoordinateSections_independent :
    LinearIndependent ℂ (fun i ↦ etaCuspDivisorSections (CanonicalQExpansion.coordinate i)) := by
  have hc : LinearIndependent ℂ CanonicalQExpansion.coordinate :=
    CanonicalQExpansion.coordinate_independent.of_comp CuspForm.toModularFormₗ
  exact hc.map' etaCuspDivisorSections (LinearMap.ker_eq_bot.mpr etaCuspDivisorSections_injective)

private theorem holomorphic_sections_rank : 9 ≤ Module.finrank ℂ (divisorSections etaPoleDivisor ⊤) := by
  simpa only [Fintype.card_fin] using canonicalCoordinateSections_independent.fintype_card_le_finrank

/-- The degree-sixteen pole bound for the nine independent cusp-form ratios is a
canonical divisor on the actual genus-nine compactified quotient. -/
theorem etaPoleDivisor_isCanonical : IsCanonicalDivisor etaPoleDivisor := by
  let D := etaPoleDivisor
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := X)
  have hgen : analyticGenus X = 9 := analyticGenus_eq_genus.trans gammaDelta63_genus
  have hKdeg : WeilDivisor.degree K = 16 := by
    rw [hK.degree_eq_two_mul_analyticGenus_sub_two, hgen]
    decide
  have hRR := finrank_divisorSheaf_euler_characteristic D
  rw [hK.finrank_divisorCechCohomology_one_eq, hgen,
    show WeilDivisor.degree D = 16 from etaPoleDivisor_degree] at hRR
  rw [(divisorSheafSectionsEquiv D ⊤).finrank_eq,
    (divisorSheafSectionsEquiv (K-D) ⊤).finrank_eq] at hRR
  have hr : 9 ≤ Module.finrank ℂ (divisorSections D ⊤) := holomorphic_sections_rank
  have hs : 0 < Module.finrank ℂ (divisorSections (K-D) ⊤) := by omega
  let : Nontrivial (divisorSections (K-D) ⊤) := Module.nontrivial_of_finrank_pos hs
  obtain ⟨s, hs0⟩ := exists_ne (0 : divisorSections (K-D) ⊤)
  have hf0 : divisorSections.toMeromorphic (K-D) s ≠ 0 :=
    (map_ne_zero_iff _ (divisorSections.toMeromorphic_injective _)).2 hs0
  let u : Additive (MeromorphicFunction X)ˣ := Additive.ofMul (Units.mk0 _ hf0)
  let P := (MeromorphicFunction.orderSystem X).principalDivisor u
  have hle : -(K-D) ≤ P := fun x ↦ by
    rw [Finsupp.neg_apply, ← WithTop.coe_le_coe]
    exact (divisorSections.neg_le_order_toMeromorphic s x).trans_eq
      (MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x).symm
  have hnonneg : 0 ≤ P - (-(K-D)) := sub_nonneg.mpr hle
  have hedeg : WeilDivisor.degree (P - (-(K-D))) = 0 := by
    rw [map_sub, map_neg, map_sub, hKdeg,
      show WeilDivisor.degree D = 16 from etaPoleDivisor_degree]
    have hP : WeilDivisor.degree P = 0 := MeromorphicFunction.degree_principalDivisor u
    rw [hP]
    decide
  have hh : P - (-(K-D)) = 0 := WeilDivisor.eq_zero_of_degree_eq_zero hnonneg hedeg
  have hP : P = D-K := (sub_eq_zero.mp hh).trans (neg_sub _ _)
  exact hK.of_linearlyEquivalent
    ((MeromorphicFunction.orderSystem X).linearlyEquivalent_iff_exists_principalDivisor.mpr ⟨u, hP⟩)

/-- The full section space of the canonical pole divisor has dimension nine. -/
theorem etaPoleDivisor_sections_finrank : Module.finrank ℂ (divisorSections etaPoleDivisor ⊤) = 9 := by
  have h := etaPoleDivisor_isCanonical.finrank_divisorCechCohomology_one_eq (0 : WeilDivisor X)
  rw [sub_zero, ← analyticGenus_eq_finrank_divisorCechCohomology,
    (divisorSheafSectionsEquiv etaPoleDivisor ⊤).finrank_eq] at h
  exact h.symm.trans (analyticGenus_eq_genus.trans gammaDelta63_genus)

/-- The nine normalized cusp-form ratios are a basis of all sections of the canonical pole divisor. -/
def canonicalCoordinateBasis : Module.Basis (Fin 9) ℂ (divisorSections etaPoleDivisor ⊤) :=
  basisOfLinearIndependentOfCardEqFinrank canonicalCoordinateSections_independent (by
    rw [Fintype.card_fin, etaPoleDivisor_sections_finrank])

@[simp]
theorem canonicalCoordinateBasis_apply (i : Fin 9) :
    canonicalCoordinateBasis i = etaCuspDivisorSections (CanonicalQExpansion.coordinate i) :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank canonicalCoordinateSections_independent _) i

@[simp]
theorem toMeromorphic_canonicalCoordinateBasis (i : Fin 9) :
    divisorSections.toMeromorphic etaPoleDivisor (canonicalCoordinateBasis i) =
      etaCuspRatio (CanonicalQExpansion.coordinate i) := by
  rw [canonicalCoordinateBasis_apply, toMeromorphic_etaCuspDivisorSections]

end
end Paper60.Level63
