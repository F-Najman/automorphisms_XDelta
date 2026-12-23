import LargeLevelGonality
import HeckeBidegree
import HeckeApplications
import ExceptionalCongruence
import ExceptionalAnalyticCusps
import ExceptionalCharacters
import ExceptionalCounts
import ExceptionalBoundaryThreshold
import ExceptionalSupersingularGonality
import SectionSeven
import SectionEight

open Paper60 CongruenceSubgroup TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

example (N p : ℕ) [NeZero N] [Fact p.Prime] (hp : ¬ p ∣ N)
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (((p : ℚ) - 1) / (12 * ((p : ℚ)^2 + 1))) * (Δ.index * Levels.psi N : ℕ) ≤
      (gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N Δ))) : ℚ) :=
  GonalityBridge.goodPrime_gammaDelta N p Δ hs hp

example {N : ℕ} (hN : N ∈ Levels.scanX0Levels)
    (hx : N ∉ ([510, 540, 570, 600, 630, 840] : List ℕ)) :
    2 * (Levels.leastMissingPrime N + 1) <
      gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 N))) :=
  GonalityBridge.scan_X0_strict hN hx

#print axioms Paper60.GonalityBridge.gamma0_index_eq
#print axioms Paper60.GonalityBridge.gammaDelta_index_eq
#print axioms Paper60.GonalityBridge.gammaDelta_withCenter_index_eq
#print axioms Paper60.GonalityBridge.gammaDelta_projective_index_eq
#print axioms Paper60.GonalityBridge.goodPrime_gammaDelta
#print axioms Paper60.GonalityBridge.goodPrime_X0
#print axioms Paper60.GonalityBridge.scan_X0_strict
#print axioms Paper60.Levels.goodPrimeGonalityBound_exceptions
#print axioms Paper60.Levels.goodPrimeGonalityBound_leastMissingPrime
#print axioms Paper60.Levels.exists_goodPrimeGonalityBound_iff
#print axioms Paper60.Levels.goodPrime_retained_levels
#print axioms Paper60.GonalityBridge.strict_of_pointCount
#print axioms Paper60.GonalityBridge.strict_X0_of_goodPrime
#print axioms Paper60.GonalityBridge.dvd_of_leastMissingPrime_eq_eleven
#print axioms Paper60.GonalityBridge.psi_of_210_dvd
#print axioms Paper60.GonalityBridge.pointCount_of_level_gt_500
#print axioms Paper60.GonalityBridge.pointCount_of_level_gt_200
#print axioms Paper60.GonalityBridge.pointCount_level_210
#print axioms Paper60.GonalityBridge.level_630_index_two
#print axioms Paper60.GonalityBridge.strict_gammaDelta_of_large_prime
#print axioms Paper60.GonalityBridge.largeLevel_gammaDelta
#print axioms Paper60.GonalityBridge.largeLevel_X0
#print axioms Paper60.Levels.goodPrimeGonalityBound_of_leastMissingPrime_ge_thirteen
#print axioms Paper60.Levels.goodPrimeGonalityBound_of_abramovich
#print axioms Paper60.Levels.x0_goodPrime_numeric_exceptions

/- The concrete point divisor counts ramification on the compact curve, including cusps. -/
example (N p : ℕ) [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
    (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (P : Analytic.Curve (gammaDelta N Δ)) :
    TauCeti.AlgebraicGeometry.WeilDivisor.degree (Hecke.pointDivisor N p Δ hg P) = (p : ℤ) + 1 := by
  exact_mod_cast Hecke.pointDivisor_degree N p Δ hg hs P

example : Nat.card (Analytic.projectiveGroup (gammaDelta 630 ExceptionalCusps.deltaFive)).CuspOrbit = 64 :=
  ExceptionalCusps.analyticCuspCount_eq
#print axioms Paper60.GonalityBridge.analytic_effective_eq_of_linearlyEquivalent_of_degree_lt_gonality
#print axioms Paper60.GonalityBridge.correspondence_eq_of_divisorClass_eq_of_two_mul_lt_gonality
#print axioms Paper60.GonalityBridge.correspondence_eq_of_picZero_endomorphisms_eq
#print axioms Paper60.GonalityBridge.twisted_correspondence_eq_of_divisorClass_eq
#print axioms Paper60.GonalityBridge.conjugate_correspondence_identity
#print axioms Paper60.GonalityBridge.iterate_correspondence_identity
#print axioms Paper60.GonalityBridge.forwardDivisorOrbit_image_subset
#print axioms Paper60.GonalityBridge.finite_forwardDivisorOrbit_image
#print axioms Paper60.GonalityBridge.mapsTo_of_infinite_forwardDivisorOrbit
#print axioms Paper60.GonalityBridge.mem_support_iterate_add
#print axioms Paper60.GonalityBridge.exists_lt_support_card_of_infinite_forwardDivisorOrbit
#print axioms Paper60.GonalityBridge.mapsTo_of_return_of_infinite_forwardDivisorOrbit
#print axioms Paper60.GonalityBridge.pushforward_principal
#print axioms Paper60.GonalityBridge.analyticCorrespondencePicZero
#print axioms Paper60.GonalityBridge.analyticBiholomorphPicZero
#print axioms Paper60.GonalityBridge.twisted_correspondence_eq_of_picZero_comp_eq
#print axioms Paper60.GonalityBridge.correspondencePointDivisor_nonneg
#print axioms Paper60.GonalityBridge.mem_support_correspondencePointDivisor
#print axioms Paper60.GonalityBridge.finite_reverse_support_correspondencePointDivisor
#print axioms Paper60.GonalityBridge.degree_correspondencePointDivisor
#print axioms Paper60.GonalityBridge.doubleCosetPointDivisor_nonneg
#print axioms Paper60.GonalityBridge.finite_reverse_support_doubleCosetPointDivisor
#print axioms Paper60.GonalityBridge.degree_doubleCosetPointDivisor
#print axioms Paper60.GonalityBridge.mem_support_doubleCosetPointDivisor_ofQuotient
#print axioms Paper60.ExceptionalCusps.deltaFive_index
#print axioms Paper60.ExceptionalCusps.cuspBorelRel_iff_units
#print axioms Paper60.ExceptionalCusps.neg_one_mem_deltaFive
#print axioms Paper60.ExceptionalCusps.card_labels
#print axioms Paper60.ExceptionalCusps.cuspRep_separated
#print axioms Paper60.ExceptionalCusps.cuspRep_frobenius
#print axioms Paper60.ExceptionalCusps.cuspRep_primitive
#print axioms Paper60.ExceptionalCusps.analyticCuspOrbitEmbedding
#print axioms Paper60.ExceptionalCusps.analyticCuspPointEmbedding
#print axioms Paper60.ExceptionalCusps.sixtyFour_le_analyticCuspCount
#print axioms Paper60.ExceptionalCusps.analyticCuspCount_eq
#print axioms Paper60.ExceptionalCusps.deltaFive_eq_quadraticFive_ker
#print axioms Paper60.ExceptionalCusps.quadraticFive_eq_legendreSym
#print axioms Paper60.ExceptionalCusps.quadraticTwentyOne_eq_legendreSym
#print axioms Paper60.ExceptionalCusps.index_two_subgroups_containing_neg_one
#print axioms Paper60.ExceptionalCusps.quadraticOneHundredFive_eq_legendreSym
#print axioms Paper60.ExceptionalCusps.exceptional_index_two_subgroups_pairwise_ne
#print axioms Paper60.ExceptionalCusps.quadraticFive_reduction_iff
#print axioms Paper60.ExceptionalCusps.quadraticTwentyOne_reduction_iff
#print axioms Paper60.ExceptionalCusps.quadraticOneHundredFive_reduction_iff
#print axioms Paper60.ExceptionalCusps.geometric_gonality_of_cusp_comparison
#print axioms Paper60.ExceptionalCounts.counts_eleven
#print axioms Paper60.ExceptionalCounts.diamond_agreement_eleven
#print axioms Paper60.ExceptionalCounts.threshold_eleven
#print axioms Paper60.ExceptionalSupersingular.index_levelGroup
#print axioms Paper60.ExceptionalSupersingular.full_determinant
#print axioms Paper60.ExceptionalSupersingular.neg_one_mem
#print axioms Paper60.ExceptionalSupersingular.scalar_mem
#print axioms Paper60.ExceptionalSupersingular.exists_fixed_sections
#print axioms Paper60.ExceptionalSupersingular.geometric_gonality_of_actual_cusps
#print axioms Paper60.ExceptionalSupersingular.levelGroup_comap_SL
#print axioms Paper60.ExceptionalSupersingular.analytic_gonality_630
#print axioms Paper60.ExceptionalSupersingular.analytic_gonality_X0_exceptions
#print axioms Paper60.Hecke.source_relIndex
#print axioms Paper60.Hecke.projective_source_relIndex
#print axioms Paper60.Hecke.projective_scale
#print axioms Paper60.Hecke.projective_source_eq_intersection
#print axioms Paper60.Hecke.target_relIndex
#print axioms Paper60.Hecke.projective_target_relIndex
#print axioms Paper60.Hecke.pointDivisor_nonneg
#print axioms Paper60.Hecke.pointDivisor_degree
#print axioms Paper60.Hecke.correspondence_identity
#print axioms Paper60.Hecke.divisorOperator_ofPoint
#print axioms Paper60.Hecke.pointDivisor_cusp_support
#print axioms Paper60.Hecke.finite_forwardDivisorOrbit_iff_cusp
#print axioms Paper60.Hecke.mem_support_iterate_divisorOperator_return
#print axioms Paper60.Hecke.divisorOperator_return_period_pos
#print axioms Paper60.Hecke.exists_lt_support_card_iterate_divisorOperator
#print axioms Paper60.Hecke.mapsTo_cusps_of_twisted_identity
#print axioms Paper60.Hecke.bijOn_cusps_of_twisted_picard
#print axioms Paper60.Hecke.bijOn_cusps_of_commuting_picard
#print axioms Paper60.Hecke.scan_strict_gammaDelta
#print axioms Paper60.Hecke.scan_bijOn_cusps_of_commuting_picard
#print axioms Paper60.Hecke.degree_firstProjection
#print axioms Paper60.Hecke.degree_secondProjection
#print axioms Paper60.Hecke.projection_bidegree
#print axioms Paper60.ExceptionalSupersingular.fixed_sections_bound
#print axioms Paper60.ExceptionalSupersingular.fixed_sum_bound
#print axioms Paper60.ExceptionalSupersingular.geometric_gonality_at_least_twenty_four
#print axioms Paper60.ExceptionalSupersingular.geometric_gonality_of_49_boundary_sections

#print axioms Paper60.GonalityBridge.strict_gammaDelta_of_pointCount
#print axioms Paper60.GonalityBridge.strict_gammaDelta_above_500
#print axioms Paper60.GonalityBridge.gonalityOrTrace_above_500
#print axioms Paper60.GonalityBridge.sectionSeven_reduction
#print axioms Paper60.GonalityBridge.sectionSeven_reduction_refined
#print axioms Paper60.GonalityBridge.sectionSeven_reduction_extra
#print axioms Paper60.GonalityBridge.gonalityOrTrace_intermediate
#print axioms Paper60.GonalityBridge.squarefree_X0_numerical
#print axioms Paper60.GonalityBridge.squarefree_X0_numerical_refined
#print axioms Paper60.GonalityBridge.squarefree_X0_numerical_extra
#print axioms Paper60.GonalityBridge.squarefree_X0_above_500
#print axioms Paper60.GonalityBridge.numerical_above_500_of_ribetHeckeCount
#print axioms Paper60.GonalityBridge.strict_X1_above_60
#print axioms Paper60.Hecke.correspondence_above_500
#print axioms Paper60.Hecke.twisted_cusps_above_500
#print axioms Paper60.Hecke.correspondence_X1_above_60
#print axioms Paper60.GonalityBridge.gonalityOrTrace_above_438
#print axioms Paper60.GonalityBridge.intermediate_numerical_of_character_bounds

#print axioms Paper60.SectionEight.pointCount_le_strict
#print axioms Paper60.SectionEight.strict_le_either
#print axioms Paper60.SectionEight.small_levels_gonality
#print axioms Paper60.SectionEight.level105_either
#print axioms Paper60.SectionEight.small_levels_either

#print axioms Paper60.GonalityBridge.sectionSeven_complete
#print axioms Paper60.GonalityBridge.squarefree_X0_numerical_complete
#print axioms Paper60.GonalityBridge.numerical_complete_of_ribetModulus
