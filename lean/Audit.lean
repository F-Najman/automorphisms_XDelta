import Paper60

open Paper60

-- Inspect the content of the targets as well as the axiom dependence of the proofs.
#print Paper60.AnalyticClassification
#print Paper60.Level63Conclusion
#print axioms Analytic.modularAutEquiv
#print axioms Analytic.card_modularAut_eq_real_normalizer_relIndex
#print axioms Paper60.gammaDeltaReal_quotientPerm_injective
#print axioms Paper60.exceptionalCharacter63_unique
#print axioms Paper60.TableOne.delta63_eq_table1
#print axioms Paper60.restrict_equiv_iff_quotientScalarTwist
#print axioms Paper60.twist_block_operator_relations
#print axioms Paper60.Levels.lemma7_2a
#print axioms Paper60.Levels.lemma7_2b
#print axioms Paper60.Levels.lemma7_2c
#print axioms Paper60.Levels.exceptionalLevels_count
#print axioms Paper60.Levels.scanX0Levels_count
#print axioms Paper60.Levels.reducedScan_count
#print axioms Paper60.gammaDelta63_genus
#print axioms Paper60.gamma0_63_genus
#print axioms Paper60.level63Forgetful_degree
#print axioms Paper60.level63Forgetful_unramified
#print axioms Paper60.level63Forgetful_card_fiber
#print axioms Paper60.DoubleCover.exists_lift_iff_isSquare
#print axioms Paper60.DoubleCover.card_lifts_of_isSquare
#print axioms Paper60.DoubleCover.lift_commutes_deck
#print axioms NormalizerLean.Table2.indices
#print axioms Paper60.Analytic.card_modularAut_formula
#print axioms Paper60.Analytic.card_aut_formula_of_analyticClassification
#print axioms Paper60.table1_modularAutomorphisms
#print axioms Paper60.level63_modularAut_count
#print axioms Paper60.level63Conclusion_iff
#print axioms Paper60.DoubleCover.geometric_quadratic_extension_lifting
#print axioms Paper60.Level63.finrank_coverField
#print axioms Paper60.Level63.functionField_lifting
#print axioms Paper60.Level63.even_order_of_kummer_presentation

-- Check the statements of the concrete level-63 results independently of the proofs.
example : Analytic.genus (gammaDelta 63 delta63) = 9 := gammaDelta63_genus
example : Nat.card {u : Analytic.Aut (gammaDelta 63 delta63) // Analytic.IsModular u} = 48 :=
  level63_modularAut_count
example : Level63Conclusion ↔ Nat.card (Analytic.Aut (gammaDelta 63 delta63)) = 96 :=
  level63Conclusion_iff

-- Proposition 9.1 on the actual analytic curves.
#print axioms Level63.biholomorphic_lifting
#print axioms Level63.card_deck
#print axioms Level63.deck_fixedPointFree
#print axioms Level63.diamond_eq_deck
#print axioms Level63.quotientDeckEquiv
#print axioms Level63.cover_class_lifting
#print axioms Level63.exists_class_fixed_by_elkies
#print axioms Level63.binaryCover_degree
#print axioms Level63.binaryCoverActionEquivSL
#print axioms Level63.elkiesBaseActionEquivPSL
#print axioms Level63.elkiesBaseAction_le_liftable
#print axioms Level63.central_and_order_of_distinct_descending
#print axioms Level63.all_lift_of_distinct_descending

-- Exact characteristic-zero arithmetic and the explicit projective models.
#print axioms Level63.CanonicalField.rootEquation_z
#print axioms Level63.CanonicalField.reduce_z
#print axioms Level63.CanonicalField.toComplex_injective
#print axioms Level63.CanonicalOrbit.projectiveWords_injective
#print axioms Level63.CanonicalOrbit.diamondMatrix_commutes_word
#print axioms Level63.CanonicalOrbit.wordUnit_stabilizes
#print axioms Level63.CanonicalOrbit.ConePoints.twoPoints_separate
#print axioms Level63.CanonicalOrbit.ConePoints.distinctModelPermutations
#print axioms Level63.CanonicalFaithful.stabilizer_toPerm_injective
#print axioms Level63.UpperNet.archivalNet_projectiveStabilizer_card
#print axioms Level63.UpperNet.quadricForms_zero
#print axioms Level63Frobenius.rootOfUnity_ratio_sq_eq_one
#print axioms Level63Frobenius.square_fixes_of_charpoly

-- Section 3, including the assumptions in the local newform realization.
#print axioms OldformMultiplicity.exists_finset_jointEigenspace_eq
#print axioms OldformMultiplicity.finrank_jointEigenspace_map_finite
#print axioms OldformMultiplicity.finrank_jointEigenspace_map
#print axioms OldformMultiplicity.finrank_jointEigenspace_eq_of_common_field
#print axioms OldformMultiplicity.finrank_jointEigenspace_transpose_eq
#print axioms OldformMultiplicity.finrank_jointEigenspace_transpose_eq_of_common_field
#print axioms OldformMultiplicity.finrank_jointEigenspace_transpose_eq_card
#print axioms OldformMultiplicity.card_twice_oldforms
#print axioms OldformMultiplicity.finrank_jointEigenspace_transpose_eq_card_of_domain
#print axioms OldformMultiplicity.finrank_jointEigenspace_transpose_eq_card_of_basis
#print axioms OldformMultiplicity.exists_basis_index_of_eigenvector
#print axioms OldformMultiplicity.finrank_jointEigenspace_transpose_eq_twice_oldforms_of_domain
#print axioms twist_character_sq_conductor_dvd
#print axioms twist_character_conductor_dvd_of_odd_order
#print axioms localDirichletGaloisCharacter_artinConductor_eq_factorization
#print axioms dirichlet_conductor_dvd_iff_local_artinConductor_le
#print axioms artinConductorExponent_comp_restrictNormalHom
#print axioms WeilInertiaModel.artinConductorExponent_character_le_of_twist
#print axioms existsWeilInertiaModel
#print axioms twist_character_conductor_dvd_of_local_weilDeligne
#print axioms faithful_on_degreeZeroClassGroup
#print axioms twice_genus_automorphismQuotient_le

noncomputable example : Fin 96 ↪ Equiv.Perm Level63.CanonicalOrbit.ConePoints.ProjectiveModel :=
  Level63.CanonicalOrbit.ConePoints.distinctModelPermutations

#print axioms Level63.CanonicalQExpansion.relations_zero
#print axioms Level63.etaCuspForm
#print axioms Level63.etaCuspForm_qExpansion_order
#print axioms Level63.CanonicalQExpansion.independent
#print axioms Level63.CanonicalQExpansion.values_onCone

-- The actual curve, its normalized coordinates, and the scope of the remaining bound.
#print Paper60.Level63.CoverAut
#print Paper60.Level63.curveAutomorphism_lower_bounds
#print Paper60.Level63.level63Conclusion_iff_upper_bound
#print axioms Paper60.Level63.CanonicalQExpansion.coordinate_coeff
#print axioms Paper60.Level63.QuadricRank.evaluate_zero_iff
#print axioms Paper60.Level63.canonicalCoordinateBasis
#print axioms Paper60.Level63.CanonicalQExpansion.projectiveField_eq_top
#print axioms Paper60.Level63.CanonicalQExpansion.growth_lower
#print axioms Paper60.Level63.exists_distinctCurveAutomorphisms
#print axioms Paper60.Level63.curveAutomorphism_lower_bounds
#print axioms Paper60.Level63.exists_nonmodular_curveAutomorphism
#print axioms Paper60.Level63.level63Conclusion_iff_upper_bound
#print axioms Paper60.Level63.card_coverAut_le_672
#print axioms Paper60.Level63.forty_eight_dvd_card_coverAut
#print Paper60.Level63.card_coverAut_eq_96_iff_lt_144
#print axioms Paper60.Level63.level63Conclusion_iff_card_lt_144

-- Proposition 9.1 on the actual compact modular curve, with no external hypotheses.
#print Paper60.Level63.card_coverAut_eq_96
#print Paper60.Level63.card_nonmodularAut_eq_48
#print Paper60.Level63.analytic_level63Conclusion
#print axioms Paper60.Level63.QuotientPencil.Tower.packedRemainderBounds
#print axioms Paper60.Level63.SexticChart.parameter_branch_squares
#print axioms Paper60.Level63.BranchObstruction.septicResultant_mod_127
#print axioms Paper60.Level63.BranchObstruction.branchJ_residues_mod127
#print axioms Paper60.Level63.card_coverAut_eq_96
#print axioms Paper60.Level63.card_nonmodularAut_eq_48
#print axioms Paper60.Level63.analytic_level63Conclusion

-- Proposition 9.1: the diamond is central; Elkies's non-modular automorphisms of X₀(63).
#print axioms Paper60.Level63.deck_central
#print axioms Paper60.gamma0_63_modularAut_count
#print axioms Paper60.Level63.card_descentHom_range
#print axioms Paper60.exists_nonmodular_gamma0_63
example : ∀ u : Level63.CoverAut, Commute u Level63.deck := Level63.deck_central
example : Nat.card {u : Analytic.Aut (gammaDelta 63 ⊤) // Analytic.IsModular u} = 24 :=
  gamma0_63_modularAut_count
example : ∃ u : Analytic.Aut (gammaDelta 63 ⊤), ¬ Analytic.IsModular u := exists_nonmodular_gamma0_63

-- Proposition 9.1: X₀(63) has exactly 48 automorphisms, all of which lift, and Aut(X)/⟨δ⟩ ≅ Aut(X₀(63)).
#print axioms Paper60.Level63.card_baseAut_eq_48
#print axioms Paper60.Level63.all_baseAut_lift
#print axioms Paper60.Level63.quotientDeckEquivBaseAut
example : Nat.card (Analytic.Aut (CongruenceSubgroup.Gamma0 63)) = 48 := Level63.card_baseAut_eq_48

-- Proposition 9.1: Aut(X₀(63)) ≅ S₄ × C₂.
#print axioms Paper60.Level63.baseAut_mulEquiv
example : Nonempty (Level63.BaseAut ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) :=
  Level63.baseAut_mulEquiv

-- Proposition 9.1, literal form (statement review of 2026-12-03, S1 and S2).
#print axioms Paper60.Level63.quotientZpowersDeckEquivBaseAut
#print axioms Paper60.Level63.quotientZpowersDeck_mulEquiv
#print axioms Paper60.gamma0_63_modularAut_count'
#print axioms Paper60.card_nonmodular_baseAut
#print axioms Paper60.isExceptionalLevel_63_iff
example : Nonempty ((Level63.CoverAut ⧸ Subgroup.zpowers Level63.deck) ≃* Level63.BaseAut) :=
  ⟨Level63.quotientZpowersDeckEquivBaseAut⟩
example : Nat.card {u : Level63.BaseAut // Analytic.IsModular u} = 24 := gamma0_63_modularAut_count'
example : Nat.card {u : Level63.BaseAut // ¬ Analytic.IsModular u} = 24 := card_nonmodular_baseAut

-- Theorem 1.1 at X₀(37). The hyperelliptic and Fricke involutions have different fixed loci.
#print axioms Paper60.gammaDelta37_genus
#print axioms Paper60.exists_involution_fixing_six_points
#print axioms Paper60.gamma0_37_modularAut_count
#print axioms Paper60.fricke37_fixed_card_le
#print axioms Paper60.exists_nonmodular_gamma0_37
example : ∃ u : Analytic.Aut (gammaDelta 37 ⊤), ¬ Analytic.IsModular u :=
  exists_nonmodular_gamma0_37

-- Table 1 cases and the modular lifting criterion.
#print axioms Paper60.table1_row13_genus_full_aut
#print axioms Paper60.table1_row24_genus_full_aut
#print axioms Paper60.table1_row25_genus_full_aut
#print axioms Paper60.table1_row26_genus_full_aut
#print axioms Paper60.table1_row31_genus_full_aut
#print axioms Paper60.table1_row35_genus_full_aut
#print axioms Paper60.modular_of_preserves_cusps_of_free
#print axioms Paper60.modular_of_preserves_cusps_and_orders

-- Class-number bounds and the three square-free levels.
#print axioms Paper60.SectionSixClassNumbers.lemma65
#print axioms Paper60.SectionSixClassNumbers.integerTail
#print axioms Paper60.SectionSixClassNumbers.squarefreeSlice

-- Modularity criterion, class-number checker, and local CM estimates.
#print axioms Paper60.CMScanWork.MarkedIff.result
#print axioms Paper60.CMScanWork.ReducedLoop.result
#print axioms Paper60.CMScanWork.Primitive.result
#print axioms Paper60.CMScanWork.ExactClass.result
#print axioms Paper60.CMScanWork.WholeClass.result
#print axioms Paper60.CMScanWork.LocalMonotone.result
#print axioms Paper60.CMScanWork.OddOne.result
#print axioms Paper60.CMScanWork.OddTwo.result
#print axioms Paper60.CMScanWork.DyadicValues.result
#print axioms Paper60.CMScanWork.SplitDominates.result
#print axioms Paper60.CMScanWork.OddKappa.result
#print axioms Paper60.CMScanWork.DyadicKappa.result
#print axioms Paper60.CMScanWork.FirstTheta.result
#print axioms Paper60.CMScanWork.RatioEstimate.result
#print axioms Paper60.CMScanWork.RatioTail.result
#print axioms Paper60.CMScanWork.FiniteTheta.result
#print axioms Paper60.CMScanWork.Lemma67.result

#print axioms Paper60.IndependentWork.FirstFailure65.result
#print axioms Paper60.IndependentWork.GammaOneFree.result
#print axioms Paper60.IndependentWork.GenusEnumeration.result
#print axioms Paper60.IndependentWork.HeckeInclusion.result
#print axioms Paper60.IndependentWork.MixedLevelConjugacy.result
#print axioms Paper60.IndependentWork.NonCMKernels.result
#print axioms Paper60.IndependentWork.Normalizer65.result
#print axioms Paper60.IndependentWork.SmallGenus.result
#print axioms Paper60.IndependentWork.Trace105.trace_cuspT11_sq
#print axioms Paper60.IndependentWork.Trace105.lt_re_trace_T_sq_of_subspace
#print axioms Paper60.IndependentWork.HeckeInclusion.S11_gt_of_trace

example : Paper60.FullScanSpec.Goal.Full68 := Paper60.FullScanWork.Full68.result
#print axioms Paper60.FullScanWork.Full68.result
example : Paper60.FullScanSpec.Goal.Full69Scan := Paper60.FullScanWork.Full69Scan.result
#print axioms Paper60.FullScanWork.Full69Scan.result
example : Paper60.FullScanSpec.Goal.Product := Paper60.FullScanWork.Product.result
#print axioms Paper60.FullScanWork.Product.result
example : Paper60.FullScanSpec.Goal.SmallFactors := Paper60.FullScanWork.SmallFactors.result
#print axioms Paper60.FullScanWork.SmallFactors.result
example : Paper60.FullScanSpec.Goal.Tails := Paper60.FullScanWork.Tails.result
#print axioms Paper60.FullScanWork.Tails.result
example : Paper60.FullScanSpec.Goal.Finite := Paper60.FullScanWork.Finite.result
#print axioms Paper60.FullScanWork.Finite.result
example : Paper60.FullScanSpec.Goal.PrimePrune := Paper60.FullScanWork.PrimePrune.result
#print axioms Paper60.FullScanWork.PrimePrune.result
example : Paper60.FullScanSpec.Goal.PowerPrune := Paper60.FullScanWork.PowerPrune.result
#print axioms Paper60.FullScanWork.PowerPrune.result
example : Paper60.FullScanSpec.Goal.MaximumWitness := Paper60.FullScanWork.MaximumWitness.result
#print axioms Paper60.FullScanWork.MaximumWitness.result
example : Paper60.FullScanSpec.Goal.DiscCoverage := Paper60.FullScanWork.DiscCoverage.result
#print axioms Paper60.FullScanWork.DiscCoverage.result
example : Paper60.FullScanSpec.Goal.ClassFast := Paper60.FullScanWork.ClassFast.result
#print axioms Paper60.FullScanWork.ClassFast.result
example : Paper60.FullScanSpec.Goal.LocalPositive := Paper60.FullScanWork.LocalPositive.result
#print axioms Paper60.FullScanWork.LocalPositive.result
example : Paper60.FullScanSpec.Goal.UnitParity := Paper60.FullScanWork.UnitParity.result
#print axioms Paper60.FullScanWork.UnitParity.result
example : Paper60.FullScanSpec.Goal.ScoreSound := Paper60.FullScanWork.ScoreSound.result
#print axioms Paper60.FullScanWork.ScoreSound.result
example : Paper60.FullScanSpec.Goal.Prefix69 := Paper60.FullScanWork.Prefix69.result
#print axioms Paper60.FullScanWork.Prefix69.result
example : Paper60.FullScanSpec.Goal.All134 := Paper60.FullScanWork.All134.result
#print axioms Paper60.FullScanWork.All134.result
example : Paper60.FullScanSpec.Goal.Global69Bound := Paper60.FullScanWork.Global69Bound.result
#print axioms Paper60.FullScanWork.Global69Bound.result
#print axioms Paper60.IndependentWork.Eta105Closure.result
#print axioms Paper60.IndependentWork.Eta105Series.result
#print axioms Paper60.IndependentWork.Eta105Assembly.result
#print axioms Paper60.IndependentWork.EllipticKernelCount.result
#print axioms Paper60.IndependentWork.MixedLevelCurves.result
#print axioms Paper60.IndependentWork.SmallX1Models.genus_Gamma1_13
#print axioms Paper60.IndependentWork.SmallX1Models.genus_gammaDelta_13_delta5
#print axioms Paper60.IndependentWork.SmallX1Models.f13Poly_separable_complex

#print axioms Paper60.IndependentWork.X13Hyperelliptic.yCoord_sq_eq_f13
#print axioms Paper60.IndependentWork.X13BranchStabilizer.result
#print axioms Paper60.X13ModelWork.CompactDescent.result
#print axioms Paper60.X13ModelWork.CuspDivisor.result
#print axioms Paper60.X13ModelWork.SexticExtension.result
#print axioms Paper60.X13ModelWork.DegreeAndGeneration.result
#print axioms Paper60.X13ModelWork.AutomorphismBound.result
#print axioms Paper60.X13ModelWork.ModularAutomorphisms.result
#print axioms Paper60.X13ModelWork.Classification.subgroup_eq_pm13
#print axioms Paper60.X13ModelWork.Classification.invariants_for_level
#print axioms Paper60.X13ModelWork.Classification.result_for_level
example : Nat.card (Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 13)) = 12 :=
  Paper60.X13ModelWork.ModularAutomorphisms.card_aut_Gamma1_13
example : ∀ u : Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 13), Paper60.Analytic.IsModular u :=
  Paper60.X13ModelWork.ModularAutomorphisms.result.2.2.2.2.1

example : Nat.card {u : Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 16) // Paper60.Analytic.IsModular u} = 8 := Paper60.OpenAILevel16Work.ModularCount.result
#print axioms Paper60.OpenAILevel16Work.ModularCount.result

example : ((Polynomial.X * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) : Polynomial ℂ).Separable) ∧ ¬ IsSquare (Paper60.IndependentWork.X16Hyperelliptic.f16 (RatFunc.X : RatFunc ℂ)) := Paper60.OpenAILevel16Work.Quintic.result
#print axioms Paper60.OpenAILevel16Work.Quintic.result

example : Paper60.CMBridgeWork.EvenCharacterTypes.ConductorLocal := Paper60.CharacterHeckeWork.ConductorLocal.result
#print axioms Paper60.CharacterHeckeWork.ConductorLocal.result

example : Paper60.CMBridgeWork.EvenCharacterTypes.EpsLocalId := Paper60.CharacterHeckeWork.EpsLocalId.result
#print axioms Paper60.CharacterHeckeWork.EpsLocalId.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 510 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke510.result
#print axioms Paper60.CharacterHeckeWork.Hecke510.result

example : 144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 630 11) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke630.result
#print axioms Paper60.CharacterHeckeWork.Hecke630.result

example : 144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 840 11) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke840.result
#print axioms Paper60.CharacterHeckeWork.Hecke840.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 720 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke720.result
#print axioms Paper60.CharacterHeckeWork.Hecke720.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1080 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke1080.result
#print axioms Paper60.CharacterHeckeWork.Hecke1080.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1440 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke1440.result
#print axioms Paper60.CharacterHeckeWork.Hecke1440.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 6912 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke6912.result
#print axioms Paper60.CharacterHeckeWork.Hecke6912.result

example : 16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 640 3) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke640.result
#print axioms Paper60.CharacterHeckeWork.Hecke640.result

example : 16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 800 3) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke800.result
#print axioms Paper60.CharacterHeckeWork.Hecke800.result

example : 16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 784 3) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke784.result
#print axioms Paper60.CharacterHeckeWork.Hecke784.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 540 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke540.result
#print axioms Paper60.CharacterHeckeWork.Hecke540.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 600 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke600.result
#print axioms Paper60.CharacterHeckeWork.Hecke600.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 900 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke900.result
#print axioms Paper60.CharacterHeckeWork.Hecke900.result

example : 196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 504 13) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke504.result
#print axioms Paper60.CharacterHeckeWork.Hecke504.result

example : 196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 756 13) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke756.result
#print axioms Paper60.CharacterHeckeWork.Hecke756.result

example : 36 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 3072 5) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke3072.result
#print axioms Paper60.CharacterHeckeWork.Hecke3072.result

example : 196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 972 13) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke972.result
#print axioms Paper60.CharacterHeckeWork.Hecke972.result

example : 9 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 567 2) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke567.result
#print axioms Paper60.CharacterHeckeWork.Hecke567.result

example : 64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 570 7) ^ 2)).re := Paper60.CharacterHeckeWork.Hecke570.result
#print axioms Paper60.CharacterHeckeWork.Hecke570.result

example : (Paper60.Levels.scanX0Levels.filter (fun n => decide (¬Paper60.Levels.combinedGonalityBound n ∨ n ∈ Paper60.Levels.exactLevels))) = [504, 510, 540, 570, 600, 630, 720, 840, 567, 640, 756, 784, 800, 900, 972, 1080, 1440, 3072, 6912] := Paper60.CharacterHeckeWork.ResidualLevelCoverage.result
#print axioms Paper60.CharacterHeckeWork.ResidualLevelCoverage.result

example : (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 510 7) ^ 2)).re) ∧
    (144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 630 11) ^ 2)).re) ∧
    (144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 840 11) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 720 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1080 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1440 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 6912 7) ^ 2)).re) ∧
    (16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 640 3) ^ 2)).re) ∧
    (16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 800 3) ^ 2)).re) ∧
    (16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 784 3) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 540 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 600 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 900 7) ^ 2)).re) ∧
    (196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 504 13) ^ 2)).re) ∧
    (196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 756 13) ^ 2)).re) ∧
    (36 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 3072 5) ^ 2)).re) ∧
    (196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 972 13) ^ 2)).re) ∧
    (9 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 567 2) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 570 7) ^ 2)).re) := Paper60.CharacterHeckeWork.ResidualTraceAssembly.result
#print axioms Paper60.CharacterHeckeWork.ResidualTraceAssembly.result

#print axioms Paper60.CharacterHeckeWork.CM504.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM504.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM504.endpoint_of_ramifiedSquare_blocks
#print axioms Paper60.CharacterHeckeWork.CM504.cmSubspace_504_le_kernel
#print axioms Paper60.CharacterHeckeWork.CM504.endpoint_of_local_kernel
#print axioms Paper60.CharacterHeckeWork.CM504.endpoint_of_local_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM510.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM510.endpoint_of_ramifiedSquare
#print axioms Paper60.CharacterHeckeWork.CM510.endpoint_of_localType
#print axioms Paper60.CharacterHeckeWork.CM540.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM540.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM540.endpoint_of_support_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM540.endpoint_of_support_pilot_extension
#print axioms Paper60.CharacterHeckeWork.CM540.endpoint_of_local_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM540.endpoint_of_local_pilot_extension
#print axioms Paper60.CharacterHeckeWork.CM567.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM567.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM567.endpoint_of_local_kernel
#print axioms Paper60.CharacterHeckeWork.CM567.endpoint_of_support_kernel37
#print axioms Paper60.CharacterHeckeWork.CM567.pilot_kernel_add_four_le
#print axioms Paper60.CharacterHeckeWork.CM567.endpoint_of_local_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM567.endpoint_of_pilot_extension
#print axioms Paper60.CharacterHeckeWork.CM570.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM570.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM570.endpoint_of_ramifiedSquare
#print axioms Paper60.CharacterHeckeWork.CM570.endpoint_of_twistLevel
#print axioms Paper60.CharacterHeckeWork.CM570.endpoint_of_localType
#print axioms Paper60.CharacterHeckeWork.CM570.endpoint_of_support_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_eq_bot
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_local
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_twistLevel_twoAdic
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_localType
#print axioms Paper60.CharacterHeckeWork.CM600.finrank_cm_add_thirty_le_of_support
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_support_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_support_two_complements
#print axioms Paper60.CharacterHeckeWork.CM600.endpoint_of_ramifiedSquare_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_eq_bot
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_ramifiedSquare_noCM3
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_twistLevel_noCM3
#print axioms Paper60.CharacterHeckeWork.CM630.pilot_kernel_add_eighteen_le
#print axioms Paper60.CharacterHeckeWork.CM630.finrank_cm_add_eighteen_le_of_ramifiedSquare
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_local_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_pilot_extension
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_local_kernel
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_twistLevel_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM630.endpoint_of_support_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_eq_bot
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_ribet
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_local
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_twistLevel_twoAdic
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_localType
#print axioms Paper60.CharacterHeckeWork.CM840.finrank_cm_add_fortyeight_le_of_ramifiedSquare
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_ramifiedSquare_dim_complement
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_ramifiedSquare_two_complements
#print axioms Paper60.CharacterHeckeWork.CM840.endpoint_of_support_dim_complement
example : ∀ (N : ℕ) [NeZero N] (D q : ℕ) (hq : q.Prime ∧ Nat.Coprime q N), TauCeti.kroneckerSym (-(D : ℤ)) q = -1 → Paper60.CMBridgeWork.DimensionBridge.cmSubspaceBy N 1 D ≤ LinearMap.ker (Paper60.CMBridgeWork.DimensionBridge.lrEndFamily N 2 (Sum.inr ⟨q,hq⟩)) := Paper60.CharacterHeckeWork.CMInertKernel.result
#print axioms Paper60.CharacterHeckeWork.CMInertKernel.result
example : ∀ (N : ℕ) [NeZero N], (∀ (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ x ∈ Paper60.CMBridgeWork.DimensionBridge.cmIndexBy N 1 D, D ∣ N) → ∀ b : ℕ → ℕ, (∀ D ∈ Paper60.CMBridgeWork.DimensionBridge.discSet N, Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspaceBy N 1 D) ≤ b D) → Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace N 1) ≤ Finset.sum (Paper60.CMBridgeWork.DimensionBridge.discSet N) b := Paper60.CharacterHeckeWork.CMResidualKernelBound.result
#print axioms Paper60.CharacterHeckeWork.CMResidualKernelBound.finrank_cmSubspace_le_of_certs
#print axioms Paper60.CharacterHeckeWork.CMResidualKernelBound.result
example : 2 * (Paper60.CMBridgeWork.DimensionBridge.B 504 1) + 1 < (Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 504) : ℤ) := Paper60.CharacterHeckeWork.CMScore504.result
#print axioms Paper60.CharacterHeckeWork.CMScore504.B_504_one
#print axioms Paper60.CharacterHeckeWork.CMScore504.result
#print axioms Paper60.CharacterHeckeWork.CMScore504.cm504_endpoint_of_finrank_le
#print axioms Paper60.CharacterHeckeWork.CMScore504.cm504_endpoint_of_ribet
example : Paper60.CMBridgeWork.DimensionBridge.RibetHeckeCount → (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 510 1) + 1 < Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 510)) ∧ (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 570 1) + 1 < Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 570)) ∧ (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 630 1) + 1 < Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 630)) ∧ (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 840 1) + 1 < Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 840)) := Paper60.CharacterHeckeWork.CMUniformFour.result
#print axioms Paper60.CharacterHeckeWork.CMUniformFour.result
#print axioms Paper60.OpenAILevel16Work.Model.XInvariant
#print axioms Paper60.OpenAILevel16Work.Model.YInvariant
#print axioms Paper60.OpenAILevel16Work.Model.YGrowth_firstColumnBezout16
#print axioms Paper60.OpenAILevel16Work.Model.YGrowth_YGrowth_scaledColumnBezout16
#print axioms Paper60.OpenAILevel16Work.Model.YGrowth_YGrowth_vecMul_nonintegral16
#print axioms Paper60.OpenAILevel16Work.Model.Nonconstant_XBernoulliNumeratorAtTwo16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_FractDiv16
#print axioms Paper60.OpenAILevel16Work.Model.Nonconstant_Nonconstant_TwoBernoulliSum16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_ScaledMatrixEntries16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_AnalyticEquation_ScaledBezout16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_XNegativeBernoulliResidues16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_XProperGcdNegativeNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_DegreeTwo_XPolarBernoulliNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_XGcdEightNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_XProperGcdPolarNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_ScaledMatrix16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_ScaleSmul16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_cuspGrowth_comp_scale16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_CompactCoordinates16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_ScaleFactors16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactCoordinateUnique16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_Genus16_CompactPolynomialRelation16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_YPoleNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_YPolarBernoulliNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_YProperGcdPolarNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_YProperGcdNegativeNumerator16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_CompactCoordinatesUniquePair16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_MDiffEtaProd16
#print axioms Paper60.OpenAILevel16Work.Model.YHolomorphic
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_XHolomorphic
#print axioms Paper60.OpenAILevel16Work.Model.Nonconstant_SiegelProdTransform16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_SiegelFirstCoordinate16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_CuspOrderNumeratorWidth16
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_CompactCoordinatesOfSiegelGrowth16
#print axioms Paper60.OpenAILevel16Work.Model.XHolomorphic
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_SiegelProdBigO16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_CompactCoordinates16
#print axioms Paper60.OpenAILevel16Work.Model.Nonconstant_X16ScaledDecayAtTwo
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_BernoulliNumeratorConversion16
#print axioms Paper60.OpenAILevel16Work.Model.Nonconstant
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_SiegelProductPositiveLeadingNorm16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_PolarGrowthExponents16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_DegreeTwo_ExtensionNonconstant16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_X16GrowthNumeratorNonneg16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_Y16GrowthNumeratorNonneg
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_UniqueCompactCoordinates16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_CuspOrderBalance16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_PolarCuspWidthArithmetic16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_PolarCuspWidthTwoArithmetic16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_WidthTwoLaurentOrders16
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_CuspGrowthEtaProd16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_PolarScaledExponents16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_ModularCount20_WidthTwoLaurentOrderOfGrowth16
#print axioms Paper60.OpenAILevel16Work.Model.XGrowth
#print axioms Paper60.OpenAILevel16Work.Model.YGrowth
#print axioms Paper60.OpenAILevel16Work.Model.YDescent
#print axioms Paper60.OpenAILevel16Work.Model.XDescent
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_CompactCoordinateOrderAtCusp16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_CompactOrderNonnegOfBounded16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_CompactOrderWidthTwo16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_PolarBottomRowResidue16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_PolarBottomRowDichotomy16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_CompactCoordinateOrderOnInterior16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_PolarScaleFactors16
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_PolarCuspOrderArithmetic16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_PolarCuspOrderPair16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_SumOfSingleDoublePole16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_PolarCuspClass16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_DegreeTwo_CompactXOrderNonnegOnOpen16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_PolarRepresentativeArithmetic16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_PolarLaurentOrders16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_PolarCuspSignedGeneratorArithmetic16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_QuinticPolarPowerOrders16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_PolarRepresentative16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_QuinticCoordinateChange16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_SiegelProdBoundedOfNumeratorNonneg16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_Genus16_XYPoleOrdersDistinct
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_PolarQuinticTermOrders16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_QuinticExpanded16
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_ScaleBezout16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_CuspCoprimeAfterScaling16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_ExactPolarOrbitReduction16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_ScaleAtCompositeCusp16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_Genus18_CompositeCuspFactorCases16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_ScaleCuspComplementCoprime16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_ModularCount18_CompositeCuspFactors16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_CompositeCuspScale16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_CompositeCuspFiniteCases16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_CompositeCuspNonpolarNumerators16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_CompositeCuspPolarResidue16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount18_ModularCount18_CompositeCuspDeterminantCoprime16
#print axioms Paper60.OpenAILevel16Work.Model.Genus18_CompositePolarFactors16
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_Genus16_CompositeScaleTranslationArithmetic
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_EtaProd16BoundedAtNonpolarCusps
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_ModularCount20_CompositeNonpolarScaledSiegelBound16
#print axioms Paper60.OpenAILevel16Work.Model.Genus20_Genus20_CompactOrdersAwayFromPolarRepresentative16
#print axioms Paper60.OpenAILevel16Work.Model.ModularCount20_NonpolarXBound16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_ScaleTriangularFactorCorrected16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_NonpolarYBound16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_NonconstantOfExtendsAtPole16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactXNonnegAtNonpolarCusp16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_Genus16_CompactYNonnegAtNonpolarCusp16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_Genus16_PolarXTotalPoleOrder
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactXOrdersAtRepresentedCusps16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_CoordinateInvariance16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_XOfPolarRepresentativeOrder16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_AnalyticEquation_CoordinateEtaHolomorphic16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_CoordinateMDiff16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_LocalMultiplicityOfDoublePole16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactCoordinatesExist16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactCoordinatesOrdersAwayFromPolarCusp16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_DegreeTwo_MapDegreeOfSingleDoublePole16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_AnalyticEquation_CompositePolarNumerators16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PolarXTotalOfRepresentativeOrder16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_PolarBernoulliSums16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactCoordinatesUnique16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_AnalyticEquation_SiegelRowNonintegral16
#print axioms Paper60.OpenAILevel16Work.Model.Genus16_CompactCoordinateInteriorOrders16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_OrderFromAdjacentGrowthBounds16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_PoleDivisor_OrderFromAdjacentGrowthBoundsY16
#print axioms Paper60.OpenAILevel16Work.Model.AnalyticEquation_AnalyticEquation_FractIntCastDivSixteen
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_FractIntCastDiv16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PolarCuspThreeWidthTwoTranslation16
#print axioms Paper60.OpenAILevel16Work.Model.DegreeTwo_DegreeTwo_CompactSpace16
#print axioms Paper60.OpenAILevel16Work.Model.PoleDivisor_PoleDivisor_PolarDiagonalResidueEven16
#print axioms Paper60.CMBridgeWork.OldMultiplicity.result
#print axioms Paper60.CMBridgeWork.LocalCharacterCount.result
#print axioms Paper60.CMBridgeWork.CMThetaForms.result
#print axioms Paper60.CMBridgeWork.BridgeAssembly.result
#print axioms Paper60.CMBridgeWork.DimensionBridge.result
#print axioms Paper60.CMBridgeWork.EvenCharacterTypes.result
#print axioms Paper60.IndependentWork.HeckeChainDecomposition.result
#print axioms Paper60.IndependentWork.HeckeChainsArithmetic.result


#print axioms Subgroup.CompactifiedQuotient.order_ofCusp_eq_of_tendsto_norm_div_rpow
#print axioms PaperLib.NumberTheory.EulerSystems.Kato.NewformTwistDescent.primitiveTwistLevel_primePow_factorization_eq_of_ne
#print axioms PaperLib.NumberTheory.EulerSystems.Kato.NewformTwistDescent.exists_pTwistMinimal_decomposition
#print axioms PaperLib.NumberTheory.EulerSystems.Kato.NewformTwistDescent.pTwistMinimal_arithmetic_trichotomy
#print axioms Paper60.CharacterHeckeWork.CM510.badPrimeNonvanishing
#print axioms Paper60.CharacterHeckeWork.CM510.cmSubspace_eq_bot_of_support_and_vanishing
#print axioms Paper60.OpenAILevel16Work.Model.x_order_polarCusp
#print axioms Paper60.OpenAILevel16Work.Model.y_order_polarCusp
#print axioms Paper60.OpenAILevel16Work.Model.x_total_pole_order
#print axioms Paper60.OpenAILevel16Work.Model.x_map_degree
#print axioms Paper60.OpenAILevel16Work.Model.x_function_field_degree
#print axioms Paper60.OpenAILevel16Work.Model.y_notMem_x_field
#print axioms Paper60.OpenAILevel16Work.Model.coordinates_generate_field
#print axioms Paper60.OpenAILevel16Work.QuinticIdentity.residual_isBigO
#print axioms Paper60.OpenAILevel16Work.QuinticIdentity.residual_order_infty
#print axioms Paper60.OpenAILevel16Work.QuinticIdentity.quintic_identity
#print axioms Paper60.OpenAILevel16Work.QuinticIdentity.exists_quintic_generators
#print axioms Paper60.OpenAILevel16Work.QuinticIdentity.quintic_identity_magma
#print axioms Paper60.OpenAILevel16Work.QuadraticModel.functionField_genus
#print axioms Paper60.OpenAILevel16Work.QuadraticModel.map_adjoin_x
#print axioms Paper60.OpenAILevel16Work.MobiusAction.exists_apply_y
#print axioms Paper60.OpenAILevel16Work.BranchAction.exists_branch_map
#print axioms Paper60.OpenAILevel16Work.Automorphisms.finite_card_fieldAut_le
#print axioms Paper60.OpenAILevel16Work.Automorphisms.isModular
#print axioms Paper60.OpenAILevel16Work.Automorphisms.card_aut
#print axioms Paper60.OpenAILevel16Work.Automorphisms.card_fieldAut
#print axioms Paper60.OpenAILevel16Work.Classification.genus_gamma1
#print axioms Paper60.OpenAILevel16Work.Classification.genus_pmOne
#print axioms Paper60.OpenAILevel16Work.Classification.isModular_pmOne
#print axioms Paper60.OpenAILevel16Work.Classification.subgroup_eq_pmOne
#print axioms Paper60.OpenAILevel16Work.Classification.result_for_level
#print axioms Paper60.X18ModelWork.ModularCount.genus_and_card_modularAut_for_level
#print axioms Paper60.X18ModelWork.BranchStabilizer.f18Poly_separable
#print axioms Paper60.X18ModelWork.BranchStabilizer.ncard_branch_stabilizer
#print axioms Paper60.X18ModelWork.YangModel.sextic_relation
#print axioms Paper60.X18ModelWork.Coordinates.exists_coordinates
#print axioms Paper60.X18ModelWork.CuspArithmetic.orders_nonnegative_away_from_infinity
#print axioms Paper60.X18ModelWork.FourierCertificate.xJet_certificate
#print axioms Paper60.X18ModelWork.FourierCertificate.wJet_certificate
#print axioms Paper60.X18ModelWork.FourierCertificate.residual_certificate
#print axioms Paper60.X18ModelWork.FourierAnalysis.residual_isBigO
#print axioms Paper60.X18ModelWork.CubicIdentity.x_order_infty
#print axioms Paper60.X18ModelWork.CubicIdentity.y_order_infty
#print axioms Paper60.X18ModelWork.CubicIdentity.exists_cubic_coordinates
#print axioms Paper60.X18ModelWork.FunctionField.x_function_field_degree
#print axioms Paper60.X18ModelWork.FunctionField.coordinates_generate_field
#print axioms Paper60.X18ModelWork.FunctionField.exists_sextic_generators
#print axioms Paper60.X18ModelWork.FunctionField.exists_quadratic_model
#print axioms Paper60.X18ModelWork.Automorphisms.exists_branch_map
#print axioms Paper60.X18ModelWork.Automorphisms.finite_card_fieldAut_le
#print axioms Paper60.X18ModelWork.Automorphisms.card_fieldAut
#print axioms Paper60.X18ModelWork.Automorphisms.isModular
#print axioms Paper60.X18ModelWork.Classification.invariants_for_level
#print axioms Paper60.X18ModelWork.Classification.result_for_level
#print axioms Paper60.X20ModelWork.ModularCount.genus_and_card_modularAut_for_level
#print axioms Paper60.X20ModelWork.Coordinates.exists_coordinates
#print axioms Paper60.X20ModelWork.CuspArithmetic.orders_nonnegative_away_from_infinity
#print axioms Paper60.X20ModelWork.FourierCertificate.residual_certificate
#print axioms Paper60.X20ModelWork.QuarticIdentity.x_order_infty
#print axioms Paper60.X20ModelWork.QuarticIdentity.y_order_infty
#print axioms Paper60.X20ModelWork.QuarticIdentity.exists_quartic_coordinates
#print axioms Paper60.X20ModelWork.PlaneQuartic.coordinates_generate_field
#print axioms Paper60.X20ModelWork.PlaneQuartic.exists_plane_quartic_generators
#print axioms Paper60.X20ModelWork.CyclicQuartic.exists_cyclic_quartic_generators
#print axioms Paper60.X20ModelWork.CyclicQuartic.binaryQuartic_zero_iff
#print axioms Paper60.X20ModelWork.CyclicQuartic.gradient_eq_zero
#print axioms Paper60.X20ModelWork.CyclicQuartic.hessian_factor
#print axioms Paper60.X20ModelWork.CyclicQuartic.binaryHessian_separable

#print axioms Paper60.exists_nonmodular_of_isExceptionalLevel
#print axioms Paper60.exceptional_modular_index_two
#print axioms Paper60.table1_row0_full_aut
#print axioms Paper60.table1_row1_full_aut
#print axioms Paper60.table1_row2_full_aut

-- Trivial-nebentypus CM vanishing at every positive squarefree level.
#print axioms Paper60.CharacterHeckeWork.CMNext.not_forall_good_prime_eq_quadratic_twist
#print axioms Paper60.CharacterHeckeWork.CMNext.not_hasCMBy_of_squarefree
#print axioms Paper60.CharacterHeckeWork.CMNext.cmSubspace_eq_bot_of_squarefree
#print axioms Paper60.CharacterHeckeWork.CMNext.finrank_cmSubspace_510
#print axioms Paper60.CharacterHeckeWork.CMNext.finrank_cmSubspace_570
#print axioms Paper60.CharacterHeckeWork.CMNext.cm_inequality_of_squarefree
#print axioms Paper60.CharacterHeckeWork.CMNext.cm_inequality_510
#print axioms Paper60.CharacterHeckeWork.CMNext.cm_inequality_570
#print axioms Paper60.WeilInertiaModel.two_le_twist_conductor_of_rank_two_of_ramified

-- Descent, normalizers and the analytic corollaries.
#print axioms Paper60.ClaudeWork.DescentModular.isModular_iff_of_descends
#print axioms Paper60.ClaudeWork.DescentModular.lemma_8_2_conclusion
#print axioms Paper60.ClaudeWork.CorollaryX1.card_modularAut_X1
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2_at_13'
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2_at_16'
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2_at_18'
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_3
#print axioms Paper60.ClaudeWork.DescentCorollaries.normalizerAut_descends
#print axioms Paper60.ClaudeWork.DescentCorollaries.projective_normalizer_pmOne_le_top
#print axioms Paper60.ClaudeWork.DescentCorollaries.corollary_1_2_descends
#print axioms Paper60.ClaudeWork.DescentCorollaries.corollary_1_2_descends_at_13
#print axioms Paper60.ClaudeWork.DescentCorollaries.corollary_1_2_descends_at_16
#print axioms Paper60.ClaudeWork.DescentCorollaries.corollary_1_2_descends_at_18
#print axioms Paper60.ClaudeWork.DescentCorollaries.remark_9_2
#print axioms Paper60.ClaudeWork.DescentCorollaries.remark_9_2_at_63
#print axioms Paper60.ClaudeWork.DescentCorollaries.remark_9_2_at_108
#print axioms Paper60.ClaudeWork.Corollary105.projective_normalizer_le_top_iff
#print axioms Paper60.ClaudeWork.Corollary105.modular_descends_of_hDelta
#print axioms Paper60.ClaudeWork.Corollary105.modular_descends_iff
#print axioms Paper60.ClaudeWork.Corollary105.card_modularAut_of_hDelta
#print axioms Paper60.ClaudeWork.Corollary105.card_modularAut_of_hDelta_of_not_dvd
#print axioms Paper60.ClaudeWork.Corollary105.corollary_10_5
#print axioms Paper60.ClaudeWork.Corollary105.corollary_10_5_of_not_dvd

-- Explicit models and the Table 1 order bounds.
#print axioms Paper60.X20ModelWork.exists_cyclicCover_model
#print axioms Paper60.X20ModelWork.card_fieldAut_le
#print axioms Paper60.X20ModelWork.card_aut
#print axioms Paper60.X20ModelWork.invariants_for_level
#print axioms Paper60.X20ModelWork.result_for_level
#print axioms Paper60.X21HyperellipticWork.FunctionField.exists_octic_generators
#print axioms Paper60.X21HyperellipticWork.Classification.result_for_delta21
#print axioms Paper60.NearHurwitzWork.table1_row6_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row10_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row16_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row17_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row20_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row27_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row37_genus_card_aut_mem
#print axioms Paper60.NearHurwitzWork.table1_row36_genus_full_aut
#print axioms Paper60.NearHurwitzWork.table1_row39_genus_full_aut
#print axioms Paper60.NearHurwitzWork.table1_row40_genus_full_aut
#print axioms Paper60.NearHurwitzWork.table1_row41_genus_full_aut

-- Point counts and trace tests for Section 7.
#print axioms Paper60.SectionSeven.smallLevelExceptions_counts
#print axioms Paper60.SectionSeven.smallLevelExceptions_nodup
#print axioms Paper60.SectionSeven.mem_smallLevelExceptions_iff
#print axioms Paper60.SectionSeven.smallLevels_reduction
#print axioms Paper60.SectionSeven.smallLevels_intermediate_reduction
#print axioms Paper60.SectionSeven.dvd_half_totient_of_mem_smallLevelExceptions
#print axioms Paper60.ClaudeWork.CorollaryX1.exists_x1_atkinLehner_system
#print axioms Paper60.ClaudeWork.CorollaryX1.x1_generated_of_all_modular
#print axioms Paper60.ClaudeWork.CorollaryX1.x1_diamonds_normal_of_all_modular
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2_full
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2_small
#print axioms Paper60.ClaudeWork.CorollaryX1.x1_generated_at_20
#print axioms Paper60.ClaudeWork.CorollaryX1.x1_diamonds_normal_at_20
#print axioms Paper60.ClaudeWork.CorollaryX1.corollary_1_2_at_20
#print axioms Paper60.Levels.goodPrimeGonalityBound_of_leastMissingPrime_ge_thirteen
#print axioms Paper60.SectionSeven.pointCountBound_of_ge_3514
#print axioms Paper60.SectionSeven.largeLevelExceptions_iff
#print axioms Paper60.SectionSeven.largeLevelPairs_iff
#print axioms Paper60.SectionSeven.strictTraceDelta_of_105
#print axioms Paper60.SectionSeven.largeTrace
#print axioms Paper60.SectionSeven.largeLevels
#print axioms Paper60.SectionSeven.Trace204.trace_bound_of_dvd51
#print axioms Paper60.SectionSeven.Trace204.strictTraceDelta_204
#print axioms Paper60.SectionSeven.two_le_genus_gamma0_of_gt_200
#print axioms Paper60.SectionSeven.MediumTrace.strictTrace_216
#print axioms Paper60.SectionSeven.MediumTrace.strictTrace_240
#print axioms Paper60.SectionSeven.MediumTrace.strictTrace_270
#print axioms Paper60.SectionSeven.MediumTrace.strictTrace_300
#print axioms Paper60.SectionSeven.cm_inequality_gamma0_of_squarefree
#print axioms Paper60.SectionSeven.cm_inequality_gamma0_of_ribetHeckeCount
#print axioms Paper60.SectionSeven.finrank_cmSubspaceDelta_top
#print axioms Paper60.SectionSeven.genus_gammaDelta_ge_index
#print axioms Paper60.SectionSeven.cm_inequality_gammaDelta_of_character_bounds
#print axioms Paper60.SectionSeven.cm_inequality_gammaDelta_of_ribetHeckeCount
#print axioms Paper60.SectionSeven.MediumTrace.gamma0_T11_sq_ge_of_15_45
#print axioms Paper60.SectionSeven.extraTrace
#print axioms Paper60.SectionSeven.mediumTrace
#print axioms Paper60.SectionSeven.remainingX0_spec
#print axioms Paper60.SectionSeven.numerical_reduction
#print axioms Paper60.SectionSeven.intermediate_numerical
#print axioms Paper60.SectionSeven.x1PointCount_iff
#print axioms Paper60.SectionSeven.x1PointCount_above_60
#print axioms Paper60.SectionSeven.Trace222.qexp_etaForm
#print axioms Paper60.SectionSeven.Trace222.trace_bound_of_plane_and_line
#print axioms Paper60.SectionSeven.Trace222.strictTraceDelta_of_fourierCertificate
#print axioms Paper60.SectionSeven.Trace222.formCoeff_eq_integral
#print axioms Paper60.SectionSeven.Trace222.fourierCertificate_of_integral
#print axioms Paper60.SectionSeven.Trace222.integral_of_jetCheck
#print axioms Paper60.SectionSeven.Trace222.strictTraceDelta_of_integralCertificate
#print axioms Paper60.SectionSeven.Trace222.candidate_check
#print axioms Paper60.SectionSeven.Trace222.strictTraceDelta_of_eulerComparison
#print axioms Paper60.SectionSeven.Trace222.intermediate_numerical_of_eulerComparison
#print axioms Paper60.SectionSeven.strictTraceDelta_of_dvd
#print axioms Paper60.SectionSeven.residualX0_spec
#print axioms Paper60.SectionSeven.reduction_of_trace222
#print axioms Paper60.SectionEight.signedPassingCount_eq
#print axioms Paper60.SectionEight.signedPassingCount_eq_table
#print axioms Paper60.SectionEight.pointCount_coverage
#print axioms Paper60.SectionSeven.Trace222.eulerComparison
#print axioms Paper60.SectionSeven.strictTraceDelta_222
#print axioms Paper60.SectionSeven.strictTraceDelta_444
#print axioms Paper60.SectionSeven.allIntermediate
#print axioms Paper60.SectionSeven.numericalAbove200
#print axioms Paper60.CMBridgeWork.CharacterExtension.extend

-- §6. The character count is unconditional. Keep the two existence
-- statements explicit when passing to actual CM newforms.
section
open Paper60.CMBridgeWork Paper60.CMBridgeWork.IdealCharacters
open NumberField

example (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) :
    BridgeAssembly.HeckeCharCount K σ D :=
  heckeCharCount σ hK hd (hd ▸ TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)

example : ThetaModularity → RibetUnramified → DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_unramified

example : ThetaGoodPrimes → RibetUnramified → DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_goodPrimes

example (hr : RibetModulus) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ :=
  cm_upper_of_modulus hr hχ

end

#print axioms Paper60.CMBridgeWork.IdealCharacters.part_compatible
#print axioms Paper60.CMBridgeWork.IdealCharacters.card_fiber
#print axioms Paper60.CMBridgeWork.IdealCharacters.primitive_iff
#print axioms Paper60.CMBridgeWork.IdealCharacters.card_primitive_fiber
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_iff
#print axioms Paper60.CMBridgeWork.IdealCharacters.units_pm
#print axioms Paper60.CMBridgeWork.IdealCharacters.count_via_parts
#print axioms Paper60.CMBridgeWork.IdealCharacters.fixed_count
#print axioms Paper60.CMBridgeWork.IdealCharacters.exact_crt
#print axioms Paper60.CMBridgeWork.IdealCharacters.allowed_product
#print axioms Paper60.CMBridgeWork.IdealCharacters.LocalShape.count
#print axioms Paper60.CMBridgeWork.IdealCharacters.global_injective
#print axioms Paper60.CMBridgeWork.IdealCharacters.global_surjective
#print axioms Paper60.CMBridgeWork.IdealCharacters.quadratic_shape
#print axioms Paper60.CMBridgeWork.IdealCharacters.lemma62
#print axioms Paper60.CMBridgeWork.IdealCharacters.lemma62_odd
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeCharCount
#print axioms Paper60.CMBridgeWork.IdealCharacters.prime_separation
#print axioms Paper60.CMBridgeWork.IdealCharacters.primitive_ext
#print axioms Paper60.CMBridgeWork.IdealCharacters.primitive_eq_of_coefficients
#print axioms Paper60.CMBridgeWork.IdealCharacters.unique_theta_character
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaSeries_count
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_nebentypus
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeRibet
#print axioms Paper60.CMBridgeWork.IdealCharacters.cmInputs
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribet_upper
#print axioms Paper60.CMBridgeWork.IdealCharacters.cm_upper
#print axioms Paper60.CMBridgeWork.IdealCharacters.intCast_mem_prime_pow_iff
#print axioms Paper60.CMBridgeWork.IdealCharacters.units_factorPow_surjective
#print axioms Paper60.CMBridgeWork.IdealCharacters.card_units_prime_pow
#print axioms Paper60.CMBridgeWork.IdealCharacters.card_units_mul_of_isCoprime
#print axioms Paper60.CMBridgeWork.IdealCharacters.units_factor_pow_mul_surjective
#print axioms Paper60.CMBridgeWork.IdealCharacters.inert_prime_ideal
#print axioms Paper60.CMBridgeWork.IdealCharacters.ramified_prime_ideal
#print axioms Paper60.CMBridgeWork.IdealCharacters.split_prime_ideals
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaInduces_of_prime_thetaCoeff
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_inert_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_inert_prime_sq
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_ramified_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_split_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_split_prime_sq
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_prime_sq_sub_thetaCoeff_sq
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_sup
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_inf
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_twoPrimePowers_of_dvd_normalized
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_twoPrimePowers_of_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_injective
#print axioms Paper60.CMBridgeWork.IdealCharacters.twoPrimePowers_one_right_injective
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.level_and_form
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.eq
#print axioms Paper60.CMBridgeWork.IdealCharacters.RibetExistence.atLevel
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetExistence_of_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_nebentypus_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount_of_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.RibetAwayAtLevel.divisibility
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaIndex_count
#print axioms Paper60.CMBridgeWork.IdealCharacters.index_le_thetaIndex
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_primitive
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_eq_of_agree
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.primitive
#print axioms Paper60.CMBridgeWork.IdealCharacters.RibetModulus.divisibility
#print axioms Paper60.CMBridgeWork.IdealCharacters.RibetUnramified.away
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount_of_unramified
#print axioms Paper60.CMBridgeWork.IdealCharacters.matchesAway_iff_trace_det
#print axioms Paper60.CMBridgeWork.IdealCharacters.cm_upper_of_modulus
#print axioms Paper60.CMBridgeWork.IdealCharacters.exact_of_common_pullback
#print axioms Paper60.CMBridgeWork.IdealCharacters.primitive_ext_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.primitive_eq_of_coefficients_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.unique_character
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaModularity.goodPrimes
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaGoodPrimes.exists_match
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetAtLevel_of_goodPrimes
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount_of_goodPrimes

#print axioms Paper60.SectionSeven.cm_inequality_of_ribetDivisibility
#print axioms Paper60.SectionSeven.cm_inequality_gammaDelta_of_ribetDivisibility
#print axioms Paper60.SectionSeven.Residual.trace_ge_matrix
#print axioms Paper60.SectionSeven.Residual.strictTrace_of_degeneracy
#print axioms Paper60.SectionSeven.Residual.etaCoeff_of_stages
#print axioms Paper60.SectionSeven.residualTraceLevels_spec
#print axioms Paper60.SectionSeven.residualTrace
#print axioms Paper60.SectionSeven.openX0_spec
#print axioms Paper60.SectionSeven.numericalAbove200_refined
#print axioms Paper60.NearHurwitzWork.not_perfect_of_index_seven
#print axioms Paper60.NearHurwitzWork.perfect_of_hurwitz_bound
#print axioms Paper60.NearHurwitzWork.table1_row6_genus_card_aut_refined
#print axioms Paper60.NearHurwitzWork.table1_row27_genus_card_aut_refined
#print axioms Paper60.SectionEight.X1Covers.cover_21
#print axioms Paper60.SectionEight.X1Covers.cover_22
#print axioms Paper60.SectionEight.X1Covers.cover_24
#print axioms Paper60.SectionEight.X1Covers.cover_30
#print axioms Paper60.SectionEight.X1Descent.isModular_iff_descends_21
#print axioms Paper60.SectionEight.X1Descent.isModular_iff_descends_24
#print axioms Paper60.SectionEight.X1Descent.card_descends_21
#print axioms Paper60.SectionEight.X1Descent.card_descends_24
#print axioms Paper60.SectionEight.X1Descent.deck_involution_21
#print axioms Paper60.SectionEight.X1Descent.deck_involution_24
#print axioms Paper60.SectionEight.X1Descent.corollary_1_2_at_21_iff_centrality
#print axioms Paper60.SectionEight.X1Descent.corollary_1_2_at_24_iff_centrality
#print axioms Paper60.SectionEight.X1Fields.finrank_x1_x0_22
#print axioms Paper60.SectionEight.X1Fields.finrank_x1_x0_30
#print axioms Paper60.SectionEight.X1Fields.squareRoot_presentation_21
#print axioms Paper60.SectionEight.X1Fields.squareRoot_presentation_24
#print axioms Paper60.SectionSeven.cm_inequality_gammaDelta_of_ribetModulus
#print axioms Paper60.CMBridgeWork.RibetRestriction.conjugation
#print axioms Paper60.CMBridgeWork.RibetRestriction.commute
#print axioms Paper60.CMBridgeWork.RibetRestriction.exists_character
#print axioms Paper60.CMBridgeWork.RibetRestriction.OnLine.continuous
#print axioms Paper60.CMBridgeWork.RibetRestriction.OnLine.split
#print axioms Paper60.CMBridgeWork.RibetRestriction.OnLine.inert
#print axioms Paper60.CMBridgeWork.IdealCharacters.primeProduct_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.RayRelation.realize
#print axioms Paper60.CMBridgeWork.IdealCharacters.prime_away_of_norm
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_prime_mul
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaInduces_all_primes
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_mem_charSpace
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_eigenform
#print axioms Paper60.CMBridgeWork.IdealCharacters.hasCMBy_of_inert_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.hasCMBy
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_at_divisor
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.expectedLevel_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaCuspForms.modularity
#print axioms Paper60.CMBridgeWork.IdealCharacters.RibetModulus.unramified
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeRibet_of_cuspForms
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount_of_cuspForms
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeRibet_iff_cuspForms_and_modulus
#print axioms Paper60.CMBridgeWork.IdealCharacters.norm_sq_heckeChar
#print axioms Paper60.CMBridgeWork.IdealCharacters.summable_thetaIdealSum
#print axioms Paper60.CMBridgeWork.IdealCharacters.hasSum_thetaCoeff
#print axioms Paper60.CMBridgeWork.IdealCharacters.qExpansion_coeff_thetaFunction
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaIdealSum_hasFPowerSeriesOnBall
#print axioms Paper60.CMBridgeWork.IdealCharacters.mdiff_thetaFunction
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaFunction_zero_at_infty
#print axioms Paper60.CMBridgeWork.IdealCharacters.tendsto_thetaFunction_slash_strip
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaFunction_zero_at_cusps
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaTransforms_iff_cuspForm
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaTransformationLaw_iff_cuspForms
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeRibet_iff_transformation_and_modulus
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount_of_transformation
#print axioms Paper60.SectionSeven.Residual.Wide.etaCoeff_of_check
#print axioms Paper60.SectionSeven.Residual.Wide.etaCoeff_of_quotient
#print axioms Paper60.SectionSeven.wideTraceLevels_spec
#print axioms Paper60.SectionSeven.wideTrace
#print axioms Paper60.SectionSeven.outstandingX0_spec
#print axioms Paper60.SectionSeven.numericalAbove200_extra
#print axioms Paper60.SectionEight.Central21.card_aut
#print axioms Paper60.SectionEight.Central21.all_modular
#print axioms Paper60.SectionEight.Central21.central_deck
#print axioms Paper60.SectionEight.Central21.corollary_1_2_at_21
#print axioms Paper60.SectionEight.Central24.normalizer_modular
#print axioms Paper60.SectionEight.Central24.odd_modular_index
#print axioms Paper60.SectionEight.Central24.card_aut_mem
#print axioms Paper60.SectionEight.CentralCovers24.genus_seven
#print axioms Paper60.SectionEight.CentralCovers24.cover_seven
#print axioms Paper60.SectionEight.CentralCovers24.modular_iff_descends_seven
#print axioms Paper60.SectionEight.CentralCovers24.two_decks
#print axioms Paper60.SectionEight.CentralGroup.not_sixteen_dvd
#print axioms Paper60.SectionEight.CentralGroup.no_eighteen
#print axioms Paper60.SectionEight.CentralQuartics.not_isomorphic_field
#print axioms Paper60.SectionEight.CentralQuartics.not_isomorphic
#print axioms Paper60.SectionEight.CentralMatrices.exists_order_six_fixed
#print axioms Paper60.SectionEight.CentralMatrices.square_deck
#print axioms Paper60.SectionEight.CentralMatrices24.noncommutative
#print axioms Paper60.SectionEight.CentralNormalizer.normalizer_eq
#print axioms Paper60.SectionEight.CentralQuartics.not_equivalent
#print axioms Paper60.SectionEight.CentralRamification.exists_order_ramificationIdx
#print axioms Paper60.SectionEight.CentralRamification.order_eighteen_of_seventy_two
#print axioms Paper60.SectionEight.CentralRamification.not_120_or_168
#print axioms Paper60.SectionEight.Central80.exclude
#print axioms Paper60.SectionEight.Central80.card_aut_ne_80
#print axioms Paper60.SectionEight.Central80.card_aut_ne_144
#print axioms Paper60.SectionEight.Central80.card_aut_ne_336
#print axioms Paper60.SectionEight.Central80.card_aut_mem
#print axioms Paper60.SectionEight.Central80.orbit_bound
#print axioms Paper60.SectionEight.Central80.sylow_count
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_quadratic_subfield
#print axioms Paper60.CMBridgeWork.IdealCharacters.not_dvd_discr_of_trivial_inertia

-- Remark 9.3. Finite Yang lattice, unit signs and conditional transfer.
#print axioms Paper60.Yang37.orbit_partition
#print axioms Paper60.Yang37.orbit_sizes
#print axioms Paper60.Yang37.inertia_candidates
#print axioms Paper60.Yang37.unit_signs
#print axioms Paper60.Yang37.generator_signs
#print axioms Paper60.Yang37.order_of_image_of_upper
#print axioms Paper60.Yang37.no_seven_of_image
#print axioms Paper60.Yang37.order_of_injective_image
#print axioms Paper60.Yang37.order_in_Yang_quotient

-- Remark 9.3. Analytic pullback, markings and comparison.
#print axioms Paper60.Yang37.pmOne_le_delta37
#print axioms Paper60.Yang37.cusp_label
#print axioms Paper60.Yang37.upstairs_injective
#print axioms Paper60.Yang37.upstairs_disjoint
#print axioms Paper60.Yang37.downstairs_eq_of_orbit
#print axioms Paper60.Yang37.degree_forget37
#print axioms Paper60.Yang37.card_orbitIndices
#print axioms Paper60.Yang37.card_orbitPoints
#print axioms Paper60.Yang37.marked_fibre
#print axioms Paper60.Yang37.marked_multiplicity
#print axioms Paper60.Yang37.pullback_marked
#print axioms Paper60.Yang37.rowPoint_mem_orbit
#print axioms Paper60.Yang37.pullback_difference
#print axioms Paper60.Yang37.pullback_coordinates
#print axioms Paper60.Yang37.pullback_coordinate_order
#print axioms Paper60.Yang37.fricke_normalizes
#print axioms Paper60.Yang37.fricke_boundary
#print axioms Paper60.Yang37.fricke_marked
#print axioms Paper60.Yang37.fricke_forget
#print axioms Paper60.Yang37.fricke_marked_zero
#print axioms Paper60.Yang37.fricke_markedDifference
#print axioms Paper60.Yang37.fricke_pullback_difference
#print axioms Paper60.Yang37.fricke_pullback_coordinates
#print axioms Paper60.Yang37.Descent.deck_over
#print axioms Paper60.Yang37.Descent.exists_pullback
#print axioms Paper60.Yang37.Descent.invariant_of_fixed
#print axioms Paper60.Yang37.Descent.class_zero_of_invariant
#print axioms Paper60.Yang37.baseMatrix_boundary
#print axioms Paper60.Yang37.baseCusp_distinct
#print axioms Paper60.Yang37.diamond_index
#print axioms Paper60.Yang37.marked_as_diamond
#print axioms Paper60.Yang37.deck_baseCusp
#print axioms Paper60.Yang37.marked_first
#print axioms Paper60.Yang37.forgetful_downstairs
#print axioms Paper60.Yang37.downstairs_eq_iff_orbit
#print axioms Paper60.Yang37.downstairs_fibre
#print axioms Paper60.Yang37.downstairs_distinct
#print axioms Paper60.Yang37.downstairs_difference
#print axioms Paper60.Yang37.Descent.cuspidal_class_zero_iff
#print axioms Paper60.Yang37.Descent.cuspidal_order
#print axioms Paper60.Yang37.point_difference_order
#print axioms Paper60.Yang37.common_order
#print axioms Paper60.Yang37.reduction_to_fourier
#print axioms Paper60.Yang37.order_of_principal_comparison
#print axioms Paper60.Yang37.remark93_of_principal_comparison

-- Section 7. Arithmetic trace checks and conditional transfer.
#print axioms Paper60.SectionSeven.ResidualTraceFormula.traceRows_checked
#print axioms Paper60.SectionSeven.ResidualTraceFormula.strict_scaledSquareTrace
#print axioms Paper60.SectionSeven.ResidualTraceFormula.strictTrace_of_comparison

-- Section 8. The compact analytic curve X₁(24).
#print axioms Paper60.SectionEight.Central48.coset_action
#print axioms Paper60.SectionEight.Central48.central_of_not_conj
#print axioms Paper60.SectionEight.Central48.unique_three
#print axioms Paper60.SectionEight.Central48.unique_three_of_noncommuting
#print axioms Paper60.SectionEight.Central48.product_fixes_four
#print axioms Paper60.SectionEight.Central48.fixed_counts
#print axioms Paper60.SectionEight.Central48.exclude_of_fixed_counts
#print axioms Paper60.SectionEight.Central48.order_two_count
#print axioms Paper60.SectionEight.Central48.order_three_count
#print axioms Paper60.SectionEight.Central48.product_count
#print axioms Paper60.SectionEight.Central48.exclude
#print axioms Paper60.SectionEight.Central48Matrices.witnesses
#print axioms Paper60.SectionEight.Central48Covers.genus_x1_24
#print axioms Paper60.SectionEight.Central48Covers.projective_relIndex
#print axioms Paper60.SectionEight.Central48Covers.cover_of_genus
#print axioms Paper60.SectionEight.Central48Covers.pmOne_le_delta24
#print axioms Paper60.SectionEight.Central48Covers.pmOne_le_seven
#print axioms Paper60.SectionEight.Central48Covers.cover_24_of_genus
#print axioms Paper60.SectionEight.Central48Covers.cover_seven_of_genus
#print axioms Paper60.SectionEight.Central48Deck.exists_involution
#print axioms Paper60.SectionEight.Central80.odd_index
#print axioms Paper60.SectionEight.Central80.possible_orders
#print axioms Paper60.SectionEight.Central80.exclude_80
#print axioms Paper60.SectionEight.Central80.exclude_144
#print axioms Paper60.SectionEight.Central80.exclude_336
#print axioms Paper60.SectionEight.Central80.two_orders
#print axioms Paper60.SectionEight.Central48Pair.pair
#print axioms Paper60.SectionEight.Central48Pair.classification
#print axioms Paper60.SectionEight.Central48Covers.genus_delta24
#print axioms Paper60.SectionEight.Central48Covers.genus_seven
#print axioms Paper60.SectionEight.Central48Covers.cover_24
#print axioms Paper60.SectionEight.Central48Covers.cover_seven
#print axioms Paper60.SectionEight.Central48.classification_24
#print axioms Paper60.SectionEight.Central48.card_aut_ne_48

-- Remark 9.3. Two eta units and the Riemann–Roch lower bound.
#print axioms Paper60.IndependentWork.GeneralizedEta.etaProd_growth_at_cusp_gcd
#print axioms Paper60.Yang37.etaUnit_invariant
#print axioms Paper60.Yang37.etaUnit_ne_zero
#print axioms Paper60.Yang37.etaUnit_exists
#print axioms Paper60.Yang37.width_one
#print axioms Paper60.Yang37.order_of_growth
#print axioms Paper60.Yang37.order_of_bounded
#print axioms Paper60.Yang37.cusp_dichotomy
#print axioms Paper60.Yang37.fourier_coeff
#print axioms Paper60.Yang37.fourier_coeff_else
#print axioms Paper60.Yang37.liftedDivisor_off
#print axioms Paper60.Yang37.signed_bernoulli
#print axioms Paper60.Yang37.etaUnit_marked_growth
#print axioms Paper60.Yang37.etaUnit_bounded
#print axioms Paper60.Yang37.etaUnit_order_bound
#print axioms Paper60.Yang37.liftedDivisor_degree
#print axioms Paper60.Yang37.etaUnit_divisor
#print axioms Paper60.Yang37.target_principal
#print axioms Paper60.Yang37.order_dvd_twenty_one
#print axioms Paper60.Yang37.five_principal_divisors
#print axioms Paper60.Yang37.five_orders_impossible
#print axioms Paper60.Yang37.exclude_small
#print axioms Paper60.Yang37.infinity_order
#print axioms Paper60.Yang37.fourier_order
#print axioms Paper60.Yang37.principal_iff
#print axioms Paper60.Yang37.principalComparison
#print axioms Paper60.Yang37.remark93
#print axioms Paper60.Yang37.fibre_pair_order

-- Full descent for the unramified degree-five cover of X₀(22).
#print axioms Paper60.SectionEight.DiamondCovers.genus_x1_22
#print axioms Paper60.SectionEight.DiamondCovers.genus_x1_30
#print axioms Paper60.SectionEight.DiamondCovers.genus_x0_22
#print axioms Paper60.SectionEight.DiamondCovers.genus_x0_30
#print axioms Paper60.SectionEight.DiamondCovers.cover_22
#print axioms Paper60.SectionEight.DiamondCovers.cover_30
#print axioms Paper60.SectionEight.DiamondDeck.card_classes
#print axioms Paper60.SectionEight.DiamondDeck.ofClass_injective
#print axioms Paper60.SectionEight.DiamondDeck.free
#print axioms Paper60.SectionEight.DiamondDeck.card_group
#print axioms Paper60.SectionEight.DiamondDeck.fibre
#print axioms Paper60.SectionEight.DiamondDeck.exists_deck
#print axioms Paper60.SectionEight.DiamondDeck.modular
#print axioms Paper60.SectionEight.DiamondDeck.mem_norm_of_descends
#print axioms Paper60.SectionEight.DiamondDeck.descends_of_mem_norm
#print axioms Paper60.SectionEight.DiamondDeck.descent_apply
#print axioms Paper60.SectionEight.DiamondDeck.descent_ker
#print axioms Paper60.SectionEight.DiamondDeck.card_norm
#print axioms Paper60.SectionEight.DiamondDeck.modular_iff
#print axioms Paper60.SectionEight.DiamondUnique.unique
#print axioms Paper60.SectionEight.DiamondInvolution.modular_group
#print axioms Paper60.SectionEight.DiamondInvolution.witnesses
#print axioms Paper60.SectionEight.DiamondFixed.involution_formula
#print axioms Paper60.SectionEight.DiamondFixed.central_of_free
#print axioms Paper60.SectionEight.DiamondFixed.genus_field
#print axioms Paper60.SectionEight.DiamondFixed.central_22
#print axioms Paper60.SectionEight.DiamondOrbit.bound
#print axioms Paper60.SectionEight.DiamondModular.projective_normalizer_eq
#print axioms Paper60.SectionEight.DiamondModular.descends
#print axioms Paper60.SectionEight.DiamondModular.modular_mem_norm
#print axioms Paper60.SectionEight.DiamondModular.lift
#print axioms Paper60.SectionEight.DiamondModular.ofClass_surjective
#print axioms Paper60.SectionEight.DiamondModular.card_lifts
#print axioms Paper60.SectionEight.Diamond120.normal
#print axioms Paper60.SectionEight.Diamond22.finite_aut
#print axioms Paper60.SectionEight.Diamond22.card_deck
#print axioms Paper60.SectionEight.Diamond22.card_modular
#print axioms Paper60.SectionEight.Diamond22.twenty_dvd
#print axioms Paper60.SectionEight.Diamond22.normal
#print axioms Paper60.SectionEight.Diamond22.norm_eq_top
#print axioms Paper60.SectionEight.Diamond22.descent_apply
#print axioms Paper60.SectionEight.Diamond22.descent_ker
#print axioms Paper60.SectionEight.Diamond22.card_aut
#print axioms Paper60.SectionEight.Diamond22.modular_iff
#print axioms Paper60.SectionEight.Diamond22.modular_mem_range
#print axioms Paper60.SectionEight.Diamond22.classification_iff
#print axioms Paper60.SectionEight.Central48.fixed_mod
#print axioms Paper60.SectionEight.Central48.hurwitz_fixed_field
#print axioms Paper60.SectionEight.DiamondModular.liftsEquiv
#print axioms Paper60.SectionEight.Diamond22.descent
#print axioms Paper60.SectionEight.Diamond22.free_five
#print axioms Paper60.SectionEight.Diamond22.three_not_dvd
#print axioms Paper60.SectionEight.Diamond22.possible_orders
#print axioms Paper60.SectionEight.DiamondAction.no_four
#print axioms Paper60.SectionEight.Central48.ram_stab
#print axioms Paper60.SectionEight.CentralRamification.isCyclic_ramificationGroup_zero
#print axioms Paper60.SectionEight.DiamondFour.count
#print axioms Paper60.SectionEight.DiamondStabilizer.cyclic_of_fixed
#print axioms Paper60.SectionEight.DiamondStabilizer.exists_four
#print axioms Paper60.SectionEight.Diamond22.eight_not_dvd
#print axioms Paper60.SectionEight.Diamond22.card_range
#print axioms Paper60.SectionEight.Diamond22.classification_22
#print axioms Paper60.SectionEight.Diamond22.mem_range_iff
#print axioms Paper60.SectionEight.Diamond22.count_lifts
#print axioms Paper60.SectionEight.Diamond22.card_modular_base

-- Level 30 and the two double covers through Table 1 row 8.
#print axioms Paper60.SectionEight.ThirtyCovers.hD
#print axioms Paper60.SectionEight.ThirtyCovers.index_D
#print axioms Paper60.SectionEight.ThirtyCovers.genus_middle
#print axioms Paper60.SectionEight.ThirtyCovers.cover_upper
#print axioms Paper60.SectionEight.ThirtyCovers.cover_lower
#print axioms Paper60.SectionEight.DiamondCovers.projective_index
#print axioms Paper60.SectionEight.DiamondMatrix.projective
#print axioms Paper60.SectionEight.DiamondMatrix.modular_group
#print axioms Paper60.SectionEight.DiamondMatrix.act_eq_one_iff
#print axioms Paper60.SectionEight.DiamondMatrix.diamond_over
#print axioms Paper60.SectionEight.DiamondMatrix.fixed_of_trace_zero
#print axioms Paper60.SectionEight.ThirtyMatrices.card_deck
#print axioms Paper60.SectionEight.ThirtyMatrices.witnesses
#print axioms Paper60.SectionEight.Thirty.genus_field
#print axioms Paper60.SectionEight.Thirty.finite_field_aut
#print axioms Paper60.SectionEight.Thirty.finite_aut
#print axioms Paper60.SectionEight.Thirty.mem_modular
#print axioms Paper60.SectionEight.Thirty.card_M
#print axioms Paper60.SectionEight.Thirty.card_K
#print axioms Paper60.SectionEight.Thirty.card_J
#print axioms Paper60.SectionEight.Thirty.tower
#print axioms Paper60.SectionEight.Thirty.J_le_K
#print axioms Paper60.SectionEight.Thirty.K_le_M
#print axioms Paper60.SectionEight.Thirty.M_le_N
#print axioms Paper60.SectionEight.Thirty.square_upper
#print axioms Paper60.SectionEight.Thirty.square_deck
#print axioms Paper60.SectionEight.Thirty.witnesses
#print axioms Paper60.SectionEight.Thirty.normalizer_le
#print axioms Paper60.SectionEight.Thirty.N_le_C
#print axioms Paper60.SectionEight.Thirty.M_le_C
#print axioms Paper60.SectionEight.Thirty.centralizer_eq
#print axioms Paper60.SectionEight.Thirty.mem_upper
#print axioms Paper60.SectionEight.Thirty.central_of_square_in_core
#print axioms Paper60.SectionEight.Thirty.central_of_index_le_three
#print axioms Paper60.SectionEight.Thirty.thirty_two_dvd
#print axioms Paper60.SectionEight.Thirty.sixty_four_dvd_normalizer
#print axioms Paper60.SectionEight.Thirty.card_centralizer
#print axioms Paper60.SectionEight.Thirty.classification_of_card
#print axioms Paper60.SectionEight.Thirty.card_C_of_middle
#print axioms Paper60.SectionEight.Central80.orbit_bound_of_genus
#print axioms Paper60.SectionEight.ThirtyBounds.not_hurwitz
#print axioms Paper60.SectionEight.ThirtyBounds.possible_orders
#print axioms Paper60.SectionEight.Thirty.possible_orders
#print axioms Paper60.SectionEight.Thirty.orders_of_card_C
#print axioms Paper60.SectionEight.ThirtyParity.no_index_two
#print axioms Paper60.SectionEight.ThirtyParity.sign_trivial
#print axioms Paper60.SectionEight.ThirtyCosets.power
#print axioms Paper60.SectionEight.ThirtyCosets.powers_in_core
#print axioms Paper60.SectionEight.ThirtyCosets.square_in_core
#print axioms Paper60.SectionEight.Thirty.central_of_index_five
#print axioms Paper60.SectionEight.Thirty.smaller_class_of_index_nine
#print axioms Paper60.SectionEight.Thirty.card_of_centralizer
#print axioms Paper60.SectionEight.Thirty.classification_iff
#print axioms Paper60.SectionEight.Thirty.classification_of_row_eight
#print axioms Paper60.NearHurwitzWork.exists_branch_finset_genus
#print axioms Paper60.SectionEight.Thirty.restriction_ker
#print axioms Paper60.SectionEight.Thirty.card_U
#print axioms Paper60.SectionEight.Thirty.U_le_range
#print axioms Paper60.SectionEight.Thirty.mem_U
#print axioms Paper60.SectionEight.Thirty.lifts_iff
#print axioms Paper60.SectionEight.Thirty.lifts_modular
#print axioms Paper60.SectionEight.Thirty.two_lifts
#print axioms Paper60.SectionEight.Thirty.four_lifts
#print axioms Paper60.SectionEight.Thirty.classification_iff_lifts
#print axioms Paper60.SectionEight.ThirtyCosets.mem_three_core
#print axioms Paper60.SectionEight.Thirty.central_of_index_nine
#print axioms Paper60.SectionEight.Thirty.central_of_odd_index
#print axioms Paper60.SectionEight.Thirty.descent_or_large_normalizer
#print axioms Paper60.SectionEight.Thirty.normalizes_generator
#print axioms Paper60.SectionEight.Thirty.genus_middle_field
#print axioms Paper60.SectionEight.Thirty.finite_middle_field
#print axioms Paper60.SectionEight.Thirty.finite_middle
#print axioms Paper60.SectionEight.Thirty.card_B
#print axioms Paper60.SectionEight.Thirty.square_lower
#print axioms Paper60.SectionEight.Thirty.lower_generator
#print axioms Paper60.SectionEight.Thirty.middle_normalizer_le
#print axioms Paper60.SectionEight.Thirty.card_R
#print axioms Paper60.SectionEight.Thirty.eight_dvd_lower
#print axioms Paper60.SectionEight.Thirty.middle_self_normalizing
#print axioms Paper60.SectionEight.Thirty.middle_orders
#print axioms Paper60.SectionEight.Thirty.upper_alternatives
#print axioms Paper60.SectionEight.Thirty.upper_orders_of_base
#print axioms Paper60.SectionEight.ThirtyTransfer.normal_of_sixteen
#print axioms Paper60.SectionEight.ThirtyBranch.normal
#print axioms Paper60.SectionEight.Thirty.index_two_of_diamond_normal
#print axioms Paper60.SectionEight.Thirty.exclude_odd_orders
#print axioms Paper60.SectionEight.Thirty.remaining_orders
#print axioms Paper60.SectionEight.Thirty.odd_orders
#print axioms Paper60.SectionEight.Thirty.full_le_lower
#print axioms Paper60.SectionEight.Thirty.card_N
#print axioms Paper60.SectionEight.Thirty.even_iff_full
#print axioms Paper60.SectionEight.Thirty.alternatives_of_full
#print axioms Paper60.SectionEight.Thirty.orders_of_lower
#print axioms Paper60.SectionEight.Thirty.classification_iff_images
#print axioms Paper60.SectionEight.ThirtyParity.no_prime_quotient
#print axioms Paper60.SectionEight.ThirtyGenusThree.five_not_dvd
#print axioms Paper60.SectionEight.Thirty.genus_lower_field
#print axioms Paper60.SectionEight.Thirty.finite_lower_field
#print axioms Paper60.SectionEight.Thirty.finite_lower
#print axioms Paper60.SectionEight.Thirty.eight_dvd_base
#print axioms Paper60.SectionEight.Thirty.five_not_dvd_base
#print axioms Paper60.SectionEight.Thirty.five_not_dvd_normalizer
#print axioms Paper60.SectionEight.Thirty.normalizer_of_320
#print axioms Paper60.SectionEight.ThirtyFiveAction.fourth_in_core
#print axioms Paper60.SectionEight.ThirtyFiveAction.centralizes_eight
#print axioms Paper60.SectionEight.ThirtyFiveAction.square_one
#print axioms Paper60.SectionEight.ThirtyFiveAction.dihedral_bound
#print axioms Paper60.SectionEight.Thirty.central_of_320
#print axioms Paper60.SectionEight.Thirty.middle_of_320
#print axioms Paper60.SectionEight.Thirty.lower_of_320
#print axioms Paper60.SectionEight.Thirty.sq_core
#print axioms Paper60.SectionEight.Thirty.central_of_small_normalizer
#print axioms Paper60.SectionEight.Thirty.normalizer_64_le_C
#print axioms Paper60.SectionEight.Thirty.dvd_128_centralizer
#print axioms Paper60.SectionEight.Thirty.central_of_192
#print axioms Paper60.SectionEight.Thirty.descent_alternatives
#print axioms Paper60.SectionEight.ThirtyFreePair.no_pair
#print axioms Paper60.SectionEight.Central80.sylow_count_of_center
#print axioms Paper60.SectionEight.Central80.exclude_of_center
#print axioms Paper60.SectionEight.Central80.orders_of_center
#print axioms Paper60.SectionEight.Thirty.center_of_normal_middle
#print axioms Paper60.SectionEight.Thirty.remaining_middle_orders
#print axioms Paper60.SectionEight.Thirty.compatible_orders
#print axioms Paper60.SectionEight.Thirty.failure_of_descent
#print axioms Paper60.SectionEight.Thirty.free_conjugate
#print axioms Paper60.SectionEight.Thirty.normalizes_conjugate
#print axioms Paper60.SectionEight.ThirtyFreePair.commute_of_distinct_squares
#print axioms Paper60.SectionEight.ThirtyQuarticClosure.squares
#print axioms Paper60.SectionEight.Thirty.central_of_three_diamonds
#print axioms Paper60.SectionEight.Thirty.six_conjugates
#print axioms Paper60.SectionEight.ThirtyFour.no_index_four
#print axioms Paper60.SectionEight.ThirtyFour.dependent
#print axioms Paper60.SectionEight.ThirtySigns.sq_mem_normalCore
#print axioms Paper60.SectionEight.Thirty.descent
#print axioms Paper60.SectionEight.Thirty.descends
#print axioms Paper60.SectionEight.Thirty.card_eq_two_mul_descend
#print axioms Paper60.SectionSeven.Brandt.card_shell_eq
#print axioms Paper60.SectionSeven.Brandt.box_of_cert
#print axioms Paper60.SectionSeven.Brandt.psd_of_ldl
#print axioms Paper60.SectionSeven.Brandt.PrimeGram.thetaForm
#print axioms Paper60.SectionSeven.Brandt.PrimeGram.coeff_thetaForm
#print axioms Paper60.SectionSeven.Brandt.isCusp_sub_of_theta
#print axioms Paper60.SectionSeven.Brandt.coeffLin_thetaCuspDiff
#print axioms Paper60.SectionSeven.Brandt.coeffLin_thetaDiff
#print axioms Paper60.SectionSeven.Residual.hecke_eq_of_jet_scaled
#print axioms Paper60.SectionSeven.Residual.strictTrace_of_degeneracy_scaled
#print axioms Paper60.SectionSeven.brandtLevels_spec
#print axioms Paper60.SectionSeven.brandtTrace
#print axioms Paper60.SectionSeven.finalX0_eq
#print axioms Paper60.SectionSeven.numericalAbove200_brandt
#print axioms Paper60.SectionSeven.Brandt.exists_isCoprime_add_mul
#print axioms Paper60.SectionSeven.Brandt.exists_Gamma0_mul_eq_gcd
#print axioms Paper60.SectionSeven.Brandt.tendsto_thetaSeries_slash_gaussSum
#print axioms Paper60.SectionSeven.Brandt.isCusp_sub_of_gaussSum
#print axioms Paper60.SectionSeven.Brandt.thetaCuspDiffGauss
#print axioms Paper60.SectionSeven.Brandt.IsoCert.gSum_eq
#print axioms Paper60.SectionSeven.Brandt.LevelGram.gaussSumC_eq
#print axioms Paper60.SectionSeven.Brandt.LevelGram.coeff_thetaForm
#print axioms Paper60.SectionSeven.Brandt.thetaDiffL
#print axioms Paper60.SectionSeven.Brandt.coeffLin_thetaDiffL
#print axioms Paper60.SectionSeven.Brandt.Level221.strictTrace221
#print axioms Paper60.SectionSeven.Brandt.Level247.strictTrace247
#print axioms Paper60.SectionSeven.Brandt.Level250.strictTrace250
#print axioms Paper60.SectionSeven.Brandt.Level289.strictTrace289
#print axioms Paper60.SectionSeven.numericalAbove200_complete

-- Canonical net on Table 1, row 8, and the level-30 classification.
#print axioms Paper60.Row30.sturm30
#print axioms Paper60.Row30.inputJet_coeff
#print axioms Paper60.Row30.jet_change
#print axioms Paper60.Row30.scaled_inv
#print axioms Paper60.Row30.rel_jet
#print axioms Paper60.Row30.rel_mf
#print axioms Paper60.Row30.eval_relations
#print axioms Paper60.Row30.etaForm_quadrics
#print axioms Paper60.Row30.qExpansion_etaCuspForm
#print axioms Paper60.Row30.etaCuspForm_ne_zero
#print axioms Paper60.Row30.etaCuspForm_order
#print axioms Paper60.Row30.polePoints_card
#print axioms Paper60.Row30.poles_degree
#print axioms Paper60.Row30.ratio_mem
#print axioms Paper60.Row30.sections_independent
#print axioms Paper60.Row30.products_independent
#print axioms Paper60.Row30.r_independent
#print axioms Paper60.Row30.products_r_independent
#print axioms Paper60.Row30.r_normalized
#print axioms Paper60.Row30.r_quadrics
#print axioms Paper60.Row30.r_generate
#print axioms Paper60.Row30.canonical_action_of_card_eq_genus
#print axioms Paper60.Row30.canonical_action
#print axioms Paper60.Row30.faithful
#print axioms Paper60.Row30.quad_net
#print axioms Paper60.Row30.quad_complete
#print axioms Paper60.Row30.net_transport
#print axioms Paper60.Row30.det_net
#print axioms Paper60.Row30.discLabel_eq
#print axioms Paper60.Row30.scalar_of_kernelLabel_eq
#print axioms Paper60.Row30.card_le_sixteen
#print axioms Paper60.Row30.field_bound
#print axioms Paper60.Row30.card_middle
#print axioms Paper60.Row30.middle_classification
#print axioms Paper60.Row30.x1_classification
#print axioms Paper60.table1_row8_genus_full_aut
#print axioms Paper60.Row30.middle_two_lifts
#print axioms Paper60.Row30.base_images
#print axioms Paper60.Row30.base_lifts

-- Canonical system and analytic order on Table 1, row 11.
#print axioms Paper60.Row33.genus_middle
#print axioms Paper60.Row33.cover_upper
#print axioms Paper60.Row33.cover_lower
#print axioms Paper60.Row33.genus_middle_field
#print axioms Paper60.Row33.finite_middle_field
#print axioms Paper60.Row33.eta_character_one_on_delta
#print axioms Paper60.Row33.qExpansion_etaForm
#print axioms Paper60.Row33.etaCuspForm
#print axioms Paper60.Row33.etaCuspForm_apply
#print axioms Paper60.Row33.etaCuspForm_one
#print axioms Paper60.Row33.denom_order
#print axioms Paper60.Row33.poles_degree
#print axioms Paper60.Row33.ratio_mem
#print axioms Paper60.Row33.faithful
#print axioms Paper60.Row33.r_generate
#print axioms Paper60.Row33.field_bound
#print axioms Paper60.Row33.modular_card
#print axioms Paper60.Row33.middle_classification
#print axioms Paper60.table1_row11_genus_full_aut
#print axioms Paper60.Row33.etaCuspForm_independent
#print axioms Paper60.Row33.det_net
#print axioms Paper60.Row33.discLabel_eq
#print axioms Paper60.Row33.centralizer_shape
#print axioms Paper60.Row33.scalar_of_kernelLabel_eq
#print axioms Paper60.Row33.card_le_eight
#print axioms Paper60.Row33.sturm33
#print axioms Paper60.Row33.rel_jet
#print axioms Paper60.Row33.eval_relations
#print axioms Paper60.Row33.sections_independent
#print axioms Paper60.Row33.products_independent
#print axioms Paper60.Row33.etaForm_quadrics
#print axioms Paper60.Row33.r_independent
#print axioms Paper60.Row33.products_r_independent
#print axioms Paper60.Row33.r_quadrics
#print axioms Paper60.Row33.quad_complete
#print axioms Paper60.Row33.net_transport

-- The transformation law for theta series of weight two.
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.thetaIdealSum_eq_latticeSums
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.level_cmLattice_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.point_mem_dual
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.isZLattice_cmLattice
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.linearTheta_S_smul
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.linearTheta_smul_eq_tsum_gaussSumTwisted
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.linearTheta_slash_of_mem_Gamma
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.linearTheta_slash_of_mem_Gamma1
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.linearTheta_cmLattice
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.latticeSum_slash
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaTransforms
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaTransformationLaw
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCuspForms
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_theta_eigenform
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_theta_newform_at_divisor
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeRibet_iff_ribetModulus
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetHeckeCount_of_modulus

-- RayArtin
#print axioms Paper60.CMBridgeWork.IdealCharacters.FrobeniusLifts.product
#print axioms Paper60.CMBridgeWork.IdealCharacters.FrobeniusLifts.congr

-- RaySplit
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_nat_mod_split_pow
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_nat_approx_split
#print axioms Paper60.CMBridgeWork.IdealCharacters.controlsNorm_or
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_labels_of_approx
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_labels_of_finiteRayPrecision

-- RayConductor
#print axioms Paper60.CMBridgeWork.IdealCharacters.remove_split_power
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_finiteRayPrecision_of_artin

-- RayRecover
#print axioms Paper60.CMBridgeWork.IdealCharacters.primeProduct_eq_of_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.rayRelation_of_away

-- RayQuotient
#print axioms Paper60.CMBridgeWork.IdealCharacters.norm_character_eq_one
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_character_field

-- RaySupport
#print axioms Paper60.CMBridgeWork.IdealCharacters.not_dvd_conductor_iff_unramified
#print axioms Paper60.CMBridgeWork.IdealCharacters.not_dvd_conductor_of_not_dvd_discr

-- ThetaLower
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.induces
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_thetaIndex_embedding
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaIndex_le_index
#print axioms Paper60.CMBridgeWork.IdealCharacters.finrank_cmSubspaceBy_ge
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_match_of_index_le
#print axioms Paper60.CMBridgeWork.IdealCharacters.isThetaOf_of_index_le
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_index_le
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_finrank_le
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetModulus_iff_index_le

-- ThetaPrimitiveLevel
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.conductor_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_primitive_nebentypus
#print axioms Paper60.CMBridgeWork.IdealCharacters.ringChar_eq_norm_of_squarefree
#print axioms Paper60.CMBridgeWork.IdealCharacters.Exact.primitive_restriction
#print axioms Paper60.CMBridgeWork.IdealCharacters.finiteRestriction_changeLevel
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_induces_product
#print axioms Paper60.CMBridgeWork.IdealCharacters.conductor_epsChar
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_primitive_restriction
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_squarefree_norm
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_squarefree_level

-- ThetaPrimitiveLevel
#print axioms Paper60.CMBridgeWork.IdealCharacters.conductor_product_of_coprime
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.conductor_product_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.theta_newform_of_ringChar_eq_norm

-- RayResidual
#print axioms Paper60.CMBridgeWork.IdealCharacters.norm_pow_sub_one_eq_of_unit_exponent
#print axioms Paper60.CMBridgeWork.IdealCharacters.exists_simultaneous_artin
#print axioms Paper60.CMBridgeWork.IdealCharacters.exponent_le_residual
#print axioms Paper60.CMBridgeWork.IdealCharacters.norm_factorization_le_of_exponents

-- ThetaMatch
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.level_and_coefficients
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.level_dvd
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.dvd_level_iff
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.exact_of_squarefree_level
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetModulus_iff_away_and_modularity
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetModulus_iff_away_and_nonsquarefree

-- ThetaExponents
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.conductor_divisors
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.of_exponent_lt

-- ThetaNewAt
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.mem_cuspFormsOldAt_of_factorization_lt
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.not_factorization_lt_of_newAt

-- ThetaLevelSupport
#print axioms Paper60.CMBridgeWork.IdealCharacters.split_conductor_of_restriction_loss
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.support_of_exponent_lt
#print axioms Paper60.CMBridgeWork.IdealCharacters.norm_support

-- ThetaDirect
#print axioms Paper60.CMBridgeWork.IdealCharacters.sum_qParam_pow_eq_zero
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaFunction_sum_zero

-- ThetaLevelDual
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.dual_frequency

-- ThetaLevelFourier
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.weightedPhase_sum_zero
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.dualMonomial_eq_qParam
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.summable_phase
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.dualClassSum_expand
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.dualClassSum_sum_zero

-- ThetaLevel
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.thetaFunction_fricke
#print axioms Paper60.CMBridgeWork.IdealCharacters.ThetaClasses.thetaFunction_fricke_sum_zero
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.vanishing_of_exponent_lt

-- ThetaPetersson
#print axioms Paper60.CMBridgeWork.IdealCharacters.newAt_of_translate_sums_zero

-- ThetaExactLevel
#print axioms Paper60.CMBridgeWork.IdealCharacters.MatchesAway.exact_of_primitive
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaModularity
#print axioms Paper60.CMBridgeWork.IdealCharacters.ribetModulus_iff_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.heckeRibet_iff_away
#print axioms Paper60.CMBridgeWork.IdealCharacters.RibetAway.heckeCount

-- TraceUnit
#print axioms Paper60.CMBridgeWork.TraceUnit.pow_dvd_norm
#print axioms Paper60.CMBridgeWork.TraceUnit.norm_le_of_conjugates
#print axioms Paper60.CMBridgeWork.TraceUnit.exists_unit_embedding

-- Row40, Table 1 at index 17
#print axioms Paper60.Row40.centralizer_shape
#print axioms Paper60.Row40.etaCuspForm_independent
#print axioms Paper60.Row40.r_mem
#print axioms Paper60.Row40.r_generate
#print axioms Paper60.Row40.field_bound
#print axioms Paper60.Row40.modular_card
#print axioms Paper60.Row40.card_middle
#print axioms Paper60.Row40.middle_classification
#print axioms Paper60.table1_row17_genus_full_aut
#print axioms Paper60.Row40.quad_net
#print axioms Paper60.Row40.params_net
#print axioms Paper60.Row40.net_symmetric
#print axioms Paper60.Row40.quad_complete
#print axioms Paper60.Row40.discLabel_eq
#print axioms Paper60.Row40.det_net
#print axioms Paper60.Row40.disc_action
#print axioms Paper60.Row40.eq_top_of_products
#print axioms Paper60.Row40.faithful
#print axioms Paper60.Row40.eta_order_infinity
#print axioms Paper60.Row40.etaJet_coeff
#print axioms Paper60.Row40.etaJet_mat
#print axioms Paper60.Row40.qExpansion_etaForm
#print axioms Paper60.Row40.eta_weight
#print axioms Paper60.Row40.eta_first_congruence
#print axioms Paper60.Row40.eta_second_congruence
#print axioms Paper60.Row40.eta_positive_orders
#print axioms Paper60.Row40.eta_character_one_on_delta
#print axioms Paper60.Row40.denom_ne_zero
#print axioms Paper60.Row40.etaCuspForm_one
#print axioms Paper60.Row40.qExpansion_etaPiece
#print axioms Paper60.Row40.one_mem_eta_periods
#print axioms Paper60.Row40.denom_order
#print axioms Paper60.Row40.width_one
#print axioms Paper60.Row40.sturm40
#print axioms Paper60.Row40.coeff_prod
#print axioms Paper60.Row40.isometry_shape
#print axioms Paper60.Row40.scalar_of_kernelLabel_eq
#print axioms Paper60.Row40.Lines.general_position
#print axioms Paper60.Row40.Lines.test₀
#print axioms Paper60.Row40.Lines.test₁
#print axioms Paper60.Row40.Lines.permutations
#print axioms Paper60.Row40.Lines.embed_injective
#print axioms Paper60.Row40.Lines.w_sq
#print axioms Paper60.Row40.Lines.det_line
#print axioms Paper60.Row40.card_le_thirty_two
#print axioms Paper60.Row40.poleCusps_card
#print axioms Paper60.Row40.polePoints_card
#print axioms Paper60.Row40.poles_degree
#print axioms Paper60.Row40.poles_nonneg
#print axioms Paper60.Row40.ratio_order_ge
#print axioms Paper60.Row40.ratio_mem
#print axioms Paper60.Row40.coverLe
#print axioms Paper60.Row40.cuspPeriod
#print axioms Paper60.Row40.ratio_order_cuspOrbitOfSL2Z
#print axioms Paper60.Row40.ratio_apply_ofQuotient
#print axioms Paper60.Row40.ratio_finitePart_ofQuotient
#print axioms Paper60.Row40.ratioLinear_injective
#print axioms Paper60.Row40.sections_independent
#print axioms Paper60.Row40.products_independent
#print axioms Paper60.Row40.secCheck
#print axioms Paper60.Row40.prodCheck
#print axioms Paper60.Row40.etaForm_jets
#print axioms Paper60.Row40.etaForm_quadrics
#print axioms Paper60.Row40.r_independent
#print axioms Paper60.Row40.products_r_independent
#print axioms Paper60.Row40.r_normalized
#print axioms Paper60.Row40.r_net
#print axioms Paper60.Row40.r_quadrics
#print axioms Paper60.Row40.rel_mf
#print axioms Paper60.Row40.eval_relations
#print axioms Paper60.Row40.rel_jet
#print axioms Paper60.Row40.net_transport

-- Row32, Table 1 at index 10
#print axioms Paper60.Row32.order_r
#print axioms Paper60.Row32.exhaustive
#print axioms Paper60.Row32.no_klein
#print axioms Paper60.Row32.z_central
#print axioms Paper60.Row32.remaining
#print axioms Paper60.Row32.exclude64
#print axioms Paper60.Row32.exclude96
#print axioms Paper60.Row32.card_aut
#print axioms Paper60.Row32.all_modular
#print axioms Paper60.table1_row10_genus_full_aut

-- Level 63, the actual weight-two Hecke operator at 127
#print axioms Paper60.Level63.HeckeAt127.heckeMatrix_cubic
#print axioms Paper60.Level63.HeckeAt127.eta_samples
#print axioms Paper60.Level63.HeckeAt127.toMatrix_T_eq
#print axioms Paper60.Level63.HeckeAt127.charpoly_T
#print axioms Paper60.Level63.HeckeAt127.T_charpoly
#print axioms Paper60.Level63.HeckeAt127.cubic_T
#print axioms Paper60.Level63.HeckeAt127.sextic_separable
#print axioms Paper60.Level63.HeckeAt127.semisimple_of_hecke127

-- The diamond involution, its eigenspaces and the base curve
#print axioms Paper60.Level63.Hecke127Diamond.diamond_as_hecke_square
#print axioms Paper60.Level63.Hecke127Diamond.toMatrix_D
#print axioms Paper60.Level63.Hecke127Diamond.D_slash
#print axioms Paper60.Level63.Hecke127Diamond.hecke_square_diamond
#print axioms Paper60.Level63.Hecke127Diamond.commute_of_commute_frobenius_sq
#print axioms Paper60.Level63.Hecke127Diamond.commute_diamond_of_commute_frobenius_sq
#print axioms Paper60.Level63.Hecke127Diamond.commute_frobenius_sq_of_equivariant
#print axioms Paper60.Level63.Hecke127Diamond.diamond_central_of_frobenius
#print axioms Paper60.Level63.Hecke127Diamond.T_eigenBasis
#print axioms Paper60.Level63.Hecke127Diamond.D_eigenBasis
#print axioms Paper60.Level63.Hecke127Diamond.commute_T_D
#print axioms Paper60.Level63.Hecke127Diamond.isCompl_plusSpace_minusSpace
#print axioms Paper60.Level63.Hecke127Diamond.finrank_plusSpace
#print axioms Paper60.Level63.Hecke127Diamond.finrank_minusSpace
#print axioms Paper60.Level63.Hecke127Diamond.charpoly_Tplus
#print axioms Paper60.Level63.Hecke127Diamond.charpoly_Tminus
#print axioms Paper60.Level63.Hecke127Diamond.plusSpace_eq_range_pullback
#print axioms Paper60.Level63.Hecke127Diamond.finrank_S0
#print axioms Paper60.Level63.Hecke127Diamond.pullback_T0
#print axioms Paper60.Level63.Hecke127Diamond.toMatrix_T0
#print axioms Paper60.Level63.Hecke127Diamond.charpoly_T0

-- Frobenius squared under the Hecke relations
#print axioms Paper60.Level63.Hecke127Descent.aeval_sextic_eq_zero
#print axioms Paper60.Level63.Hecke127Descent.aeval_frobeniusPolynomial_of_hasEigenvalue
#print axioms Paper60.Level63.Hecke127Descent.injective_of_hecke127
#print axioms Paper60.Level63.Hecke127Descent.eigenvalueRatioBound_of_hecke127
#print axioms Paper60.Level63.Hecke127Descent.square_of_hecke127
#print axioms Paper60.Level63.Hecke127Descent.diamond_central_of_hecke127
#print axioms Paper60.Level63.Hecke127Descent.square_of_hecke127_quadratic
#print axioms Paper60.Level63.Hecke127Descent.quadratic_T0

-- Rows 16 and 17, double cover and conditional descent
#print axioms Paper60.Row40Hecke.Da_le_Db
#print axioms Paper60.Row40Hecke.relIndex_Da_Db
#print axioms Paper60.Row40Hecke.nine_mem_Db_not_mem_Da
#print axioms Paper60.Row40Hecke.cover
#print axioms Paper60.Row40Hecke.card_deckGroup
#print axioms Paper60.Row40Hecke.deck_modular
#print axioms Paper60.Row40Hecke.card_deckNormalizer_le
#print axioms Paper60.Row40Hecke.deckNormalizer_modular
#print axioms Paper60.Row40Hecke.row16_of_normal
#print axioms Paper60.Row40Hecke.deckGroup_normal_of_fibres
#print axioms Paper60.Row40Hecke.row16_of_fibres

-- Row 17, the level-40 Hecke operator on the genus-five quotient
#print axioms Paper60.Row40Hecke.samples
#print axioms Paper60.Row40Hecke.normalized_square
#print axioms Paper60.Row40Hecke.span_etaCuspForm
#print axioms Paper60.Row40Hecke.basis40
#print axioms Paper60.Row40Hecke.finrank_S40
#print axioms Paper60.Row40Hecke.coeff_etaCuspForm
#print axioms Paper60.Row40Hecke.repr_eq_pivots
#print axioms Paper60.Row40Hecke.eq_of_pivots
#print axioms Paper60.Row40Hecke.coeff_etaSeries_49
#print axioms Paper60.Row40Hecke.at49_eq
#print axioms Paper60.Row40Hecke.coeffLM_49
#print axioms Paper60.Row40Hecke.E7_etaCuspForm
#print axioms Paper60.Row40Hecke.E7inv_etaCuspForm
#print axioms Paper60.Row40Hecke.T7_etaCuspForm
#print axioms Paper60.Row40Hecke.toMatrix_T7
#print axioms Paper60.Row40Hecke.toMatrix_E7
#print axioms Paper60.Row40Hecke.toMatrix_E7inv
#print axioms Paper60.Row40Hecke.toMatrix_B
#print axioms Paper60.Row40Hecke.charpoly_B

-- Row 16, eigenspaces of the relative diamond and the conditional identity
#print axioms Paper60.Row40Hecke.delta_sq
#print axioms Paper60.Row40Hecke.pullbackY_injective
#print axioms Paper60.Row40Hecke.pullbackY_T7
#print axioms Paper60.Row40Hecke.pullbackY_diamond
#print axioms Paper60.Row40Hecke.pullbackY_E7
#print axioms Paper60.Row40Hecke.pullbackY_B
#print axioms Paper60.Row40Hecke.delta_pullbackY
#print axioms Paper60.Row40Hecke.delta_eq_self_iff
#print axioms Paper60.Row40Hecke.eigenspace_delta_one
#print axioms Paper60.Row40Hecke.finrank_eigenspace_delta_one
#print axioms Paper60.Row40Hecke.B_quadratic
#print axioms Paper60.Row40Hecke.B_quadratic_of_delta
#print axioms Paper60.Row40Hecke.identity_iff
#print axioms Paper60.Row40Hecke.identity_of_minus

-- Row 16, conditional Frobenius separation
#print axioms Paper60.Row40Hecke.Normality.seven_dvd_of_root
#print axioms Paper60.Row40Hecke.Normality.isCoprime_quartic
#print axioms Paper60.Row40Hecke.Normality.commute_delta_of_commute_frobenius_pow
#print axioms Paper60.Row40Hecke.Normality.commute_of_frobenius_equivariant
#print axioms Paper60.Row40Hecke.deckGroup_normal_of_central
#print axioms Paper60.Row40Hecke.row16_of_frobenius_realization

-- Row 16. Dimension bound on the genus-nine curve
#print axioms Paper60.Row40Hecke.DimX.coe_denomX
#print axioms Paper60.Row40Hecke.DimX.denomX_ne_zero
#print axioms Paper60.Row40Hecke.DimX.denomX_order
#print axioms Paper60.Row40Hecke.DimX.ratio_apply_ofQuotient
#print axioms Paper60.Row40Hecke.DimX.ratio_finitePart_ofQuotient
#print axioms Paper60.Row40Hecke.DimX.ratioLinear_injective
#print axioms Paper60.Row40Hecke.DimX.coverLe
#print axioms Paper60.Row40Hecke.DimX.cuspPeriod
#print axioms Paper60.Row40Hecke.DimX.ratio_order_cuspOrbitOfSL2Z
#print axioms Paper60.Row40Hecke.DimX.poleCusps_card
#print axioms Paper60.Row40Hecke.DimX.polePoints_card
#print axioms Paper60.Row40Hecke.DimX.poles_degree
#print axioms Paper60.Row40Hecke.DimX.poles_nonneg
#print axioms Paper60.Row40Hecke.DimX.ratio_order_ge
#print axioms Paper60.Row40Hecke.DimX.ratio_mem
#print axioms Paper60.Row40Hecke.DimX.finrank_SX_le
#print axioms Paper60.Row40Hecke.DimX.finiteDimensional_SX

-- Row 16. Characters of the Eisenstein factors
#print axioms Paper60.Row40Hecke.Minus.kappa40_apply
#print axioms Paper60.Row40Hecke.Minus.kappa8_apply
#print axioms Paper60.Row40Hecke.Minus.psi5_apply
#print axioms Paper60.Row40Hecke.Minus.psi5bar_apply
#print axioms Paper60.Row40Hecke.Minus.isPrimitive_of_forall_not_factorsThrough
#print axioms Paper60.Row40Hecke.Minus.not_factorsThrough_of_unit
#print axioms Paper60.Row40Hecke.Minus.kappa40Z_isPrimitive
#print axioms Paper60.Row40Hecke.Minus.chi8_isPrimitive
#print axioms Paper60.Row40Hecke.Minus.kappa40_isPrimitive
#print axioms Paper60.Row40Hecke.Minus.kappa8_isPrimitive
#print axioms Paper60.Row40Hecke.Minus.psi5_isPrimitive
#print axioms Paper60.Row40Hecke.Minus.psi5bar_isPrimitive

-- Row 16. Cuspidality and diamond signs
#print axioms Paper60.Row40Hecke.Minus.constantTermAt_Ea_eq_zero
#print axioms Paper60.Row40Hecke.Minus.constantTermAt_Eb_eq_zero_of_dvd
#print axioms Paper60.Row40Hecke.Minus.constantTermAt_Eb_eq_zero_of_isUnit
#print axioms Paper60.Row40Hecke.Minus.Pmod_mem_cuspFormSubmodule
#print axioms Paper60.Row40Hecke.Minus.coe_Pc
#print axioms Paper60.Row40Hecke.Minus.diamondOpCusp_Pc
#print axioms Paper60.Row40Hecke.Minus.chiP_eq_totZ
#print axioms Paper60.Row40Hecke.Minus.totZ_delta
#print axioms Paper60.Row40Hecke.Minus.totZ_nine
#print axioms Paper60.Row40Hecke.Minus.Pc_mem_range
#print axioms Paper60.Row40Hecke.Minus.resH_PX
#print axioms Paper60.Row40Hecke.Minus.coe_PX
#print axioms Paper60.Row40Hecke.Minus.delta_PX

-- Row 16. Exact Gaussian integer coefficients
#print axioms Paper60.Row40Hecke.Minus.coeff_Ea
#print axioms Paper60.Row40Hecke.Minus.coeff_Eb
#print axioms Paper60.Row40Hecke.Minus.coeff_Pc

-- Row 16. Hecke action and pivot matrix
#print axioms Paper60.Row40Hecke.Minus.coeffX_apply
#print axioms Paper60.Row40Hecke.Minus.coeffX_heckeH
#print axioms Paper60.Row40Hecke.Minus.coeffX_U2X
#print axioms Paper60.Row40Hecke.Minus.coeffX_T7X
#print axioms Paper60.Row40Hecke.Minus.diamondH_heckeH
#print axioms Paper60.Row40Hecke.Minus.delta_heckeH_of_minus
#print axioms Paper60.Row40Hecke.Minus.delta_minusBasis
#print axioms Paper60.Row40Hecke.Minus.coeffX_P1
#print axioms Paper60.Row40Hecke.Minus.coeffX_P2
#print axioms Paper60.Row40Hecke.Minus.coeffX_minusBasis
#print axioms Paper60.Row40Hecke.Minus.pivotMatrix_mul_adj
#print axioms Paper60.Row40Hecke.Minus.eq_zero_of_pivots

-- Row 16. Spanning, Hecke vanishing and the full cusp-space identity
#print axioms Paper60.Row40Hecke.Minus.coeffX_sum
#print axioms Paper60.Row40Hecke.Minus.coeffs_eq_zero
#print axioms Paper60.Row40Hecke.Minus.minusBasis_linearIndependent
#print axioms Paper60.Row40Hecke.Minus.finrank_W
#print axioms Paper60.Row40Hecke.Minus.W_le_minus
#print axioms Paper60.Row40Hecke.Minus.mem_W_of_minus
#print axioms Paper60.Row40Hecke.Minus.coeffPZ_seven
#print axioms Paper60.Row40Hecke.Minus.coeffX_T7X_minusBasis
#print axioms Paper60.Row40Hecke.Minus.T7X_minusBasis
#print axioms Paper60.Row40Hecke.Minus.T7X_minus
#print axioms Paper60.Row40Hecke.Minus.identity

-- An automorphism fixing a point bounds the entire group
#print axioms Paper60.FullLevel.deficit_bound
#print axioms Paper60.FullLevel.fixed_point_bound

-- The full-level modular group, its exact kernel and its image
#print axioms Paper60.FullLevel.action
#print axioms Paper60.FullLevel.ker_action
#print axioms Paper60.FullLevel.card_range
#print axioms Paper60.FullLevel.T_pow
#print axioms Paper60.FullLevel.order_T
#print axioms Paper60.FullLevel.T_fixes_infinity
#print axioms Paper60.FullLevel.genus_field
#print axioms Paper60.FullLevel.genus_formula
#print axioms Paper60.FullLevel.genus_ge_two
#print axioms Paper60.FullLevel.finite_field_aut
#print axioms Paper60.FullLevel.finite_aut
#print axioms Paper60.FullLevel.card_aut_le
#print axioms Paper60.FullLevel.card_aut
#print axioms Paper60.FullLevel.action_surjective
#print axioms Paper60.FullLevel.all_modular
#print axioms Paper60.FullLevel.twice_card_aut
#print axioms Paper60.FullLevel.reduction
#print axioms Paper60.FullLevel.ker_reduction
#print axioms Paper60.FullLevel.autEquiv
#print axioms Paper60.FullLevel.autEquiv_action

-- The diagonal change of level and the index formula
#print axioms Paper60.FullLevel.genus_congr
#print axioms Paper60.FullLevel.autCongr
#print axioms Paper60.FullLevel.isModular_transport
#print axioms Paper60.FullLevel.project_conjugate
#print axioms Paper60.FullLevel.square_conjugate
#print axioms Paper60.FullLevel.squareIso
#print axioms Paper60.FullLevel.mixedIso
#print axioms Paper60.FullLevel.square_genus
#print axioms Paper60.FullLevel.square_genus_ge_two
#print axioms Paper60.FullLevel.squareAutEquiv
#print axioms Paper60.FullLevel.square_all_modular
#print axioms Paper60.FullLevel.square_twice_card_aut
#print axioms Paper60.FullLevel.nStar_eq_one
#print axioms Paper60.FullLevel.wStar_eq_one
#print axioms Paper60.FullLevel.square_card_formula

-- The two changes of level at 49 and 50
#print axioms Paper60.FullLevel.delta49
#print axioms Paper60.FullLevel.delta50_mod10
#print axioms Paper60.FullLevel.delta50
#print axioms Paper60.FullLevel.gamma1_two
#print axioms Paper60.FullLevel.mixed_five
#print axioms Paper60.FullLevel.iso49
#print axioms Paper60.FullLevel.iso50
#print axioms Paper60.FullLevel.table2_delta49
#print axioms Paper60.FullLevel.table2_delta50
#print axioms Paper60.FullLevel.level49
#print axioms Paper60.FullLevel.level50

-- Eight full automorphism orders in Table 2
#print axioms Paper60.FullLevel.TableTwo.provedRows
#print axioms Paper60.FullLevel.TableTwo.card_provedRows
#print axioms Paper60.FullLevel.TableTwo.full_orders

-- Table 1 row 20 at level 45
#print axioms Paper60.Row45.rel_jet
#print axioms Paper60.Row45.secCheck
#print axioms Paper60.Row45.prodCheck
#print axioms Paper60.Row45.rotated_relation
#print axioms Paper60.Row45.det_net
#print axioms Paper60.Row45.conic_nonsingular
#print axioms Paper60.Row45.row20_of_field_bound
#print axioms Paper60.Row45.field_bound
#print axioms Paper60.table1_row20_genus_full_aut

-- Full groups of X₀(48) and X₀(72)
#print axioms Paper60.X0Aut.L48.orderOf_eAut
#print axioms Paper60.X0Aut.L48.eAut_x1
#print axioms Paper60.X0Aut.L48.genus_H
#print axioms Paper60.X0Aut.L48.modular_card
#print axioms Paper60.X0Aut.X0_48_full_aut
#print axioms Paper60.X0Aut.card_modular_top
#print axioms Paper60.X0Aut.L72.genus_H
#print axioms Paper60.X0Aut.L72.modular_card
#print axioms Paper60.X0Aut.X0_72_full_aut

-- Row 21 at level 48, prime 5
#print axioms Paper60.Table1Row21.row21_of_frobenius_realization
#print axioms Paper60.Table1Row21.delta_sq
#print axioms Paper60.Table1Row21.T5X_plus
#print axioms Paper60.Table1Row21.T5X_minus
#print axioms Paper60.Table1Row21.row21_of_commute
#print axioms Paper60.Table1Row21.descends_of_commute
#print axioms Paper60.Table1Row21.deck_eq
#print axioms Paper60.Table1Row21.DimX.finrank_SX_le
#print axioms Paper60.Table1Row21.L48.cuspGenerator_mem_iff
#print axioms Paper60.Table1Row21.L48.cusps
#print axioms Paper60.Table1Row21.L48.genus_H
#print axioms Paper60.Table1Row21.Normality.commute_of_scalar_side
#print axioms Paper60.Table1Row21.Normality.commute_of_frobenius_equivariant
#print axioms Paper60.Table1Row21.Plus.independent_samples
#print axioms Paper60.Table1Row21.Plus.sample_bound
#print axioms Paper60.Table1Row21.Plus.hecke_samples
#print axioms Paper60.Table1Row21.Minus.independent_samples
#print axioms Paper60.Table1Row21.Minus.sample_bound
#print axioms Paper60.Table1Row21.Minus.hecke_samples

-- Row 22 at level 48, prime 7
#print axioms Paper60.Table1Row22.row22_of_frobenius_realization
#print axioms Paper60.Table1Row22.delta_sq
#print axioms Paper60.Table1Row22.T7X_plus
#print axioms Paper60.Table1Row22.T7X_minus
#print axioms Paper60.Table1Row22.row22_of_commute
#print axioms Paper60.Table1Row22.descends_of_commute
#print axioms Paper60.Table1Row22.deck_eq
#print axioms Paper60.Table1Row22.DimX.finrank_SX_le
#print axioms Paper60.Table1Row22.L48.cuspGenerator_mem_iff
#print axioms Paper60.Table1Row22.L48.cusps
#print axioms Paper60.Table1Row22.L48.genus_H
#print axioms Paper60.Table1Row22.Plus.independent_samples
#print axioms Paper60.Table1Row22.Plus.sample_bound
#print axioms Paper60.Table1Row22.Plus.hecke_samples
#print axioms Paper60.Table1Row22.Minus.independent_samples
#print axioms Paper60.Table1Row22.Minus.sample_bound
#print axioms Paper60.Table1Row22.Minus.hecke_samples

-- Row 23 at level 48, prime 13
#print axioms Paper60.Row48Hecke.row23_of_frobenius_realization
#print axioms Paper60.Row48Hecke.delta_sq
#print axioms Paper60.Row48Hecke.T13X_add_two
#print axioms Paper60.Row48Hecke.T13X_cube
#print axioms Paper60.Row48Hecke.T13X_plus
#print axioms Paper60.Row48Hecke.T13X_minus
#print axioms Paper60.Row48Hecke.row23_of_commute
#print axioms Paper60.Row48Hecke.exists_deck_of_forget_eq
#print axioms Paper60.Row48Hecke.descends_of_commute
#print axioms Paper60.Row48Hecke.deck_eq
#print axioms Paper60.Row48Hecke.DimX.finrank_SX_le
#print axioms Paper60.Row48Hecke.L48a.cuspGenerator_mem_iff
#print axioms Paper60.Row48Hecke.L48a.cusps
#print axioms Paper60.Row48Hecke.L48a.genus_H
#print axioms Paper60.Row48Hecke.mem_Wp_of_delta
#print axioms Paper60.Row48Hecke.mem_Wm_of_delta
#print axioms Paper60.Row48Hecke.Normality.commute_delta_of_commute_frobenius_pow
#print axioms Paper60.Row48Hecke.Normality.commute_of_frobenius_equivariant
#print axioms Paper60.Row48Hecke.Plus.hecke_scalar
#print axioms Paper60.Row48Hecke.Plus.independent_samples
#print axioms Paper60.Row48Hecke.Plus.sample_bound
#print axioms Paper60.Row48Hecke.Plus.hecke_samples
#print axioms Paper60.Row48Hecke.Minus.hecke_cube
#print axioms Paper60.Row48Hecke.Minus.independent_samples
#print axioms Paper60.Row48Hecke.Minus.sample_bound
#print axioms Paper60.Row48Hecke.Minus.hecke_samples

-- Row 33 at level 72, prime 37
#print axioms Paper60.Table1Row33.row33_of_frobenius_realization
#print axioms Paper60.Table1Row33.delta_sq
#print axioms Paper60.Table1Row33.T37X_plus
#print axioms Paper60.Table1Row33.T37X_minus
#print axioms Paper60.Table1Row33.row33_of_commute
#print axioms Paper60.Table1Row33.descends_of_commute
#print axioms Paper60.Table1Row33.deck_eq
#print axioms Paper60.Table1Row33.DimX.finrank_SX_le
#print axioms Paper60.Table1Row33.L72b.cuspGenerator_mem_iff
#print axioms Paper60.Table1Row33.L72b.cusps
#print axioms Paper60.Table1Row33.L72b.genus_H
#print axioms Paper60.Table1Row33.Plus.hecke_quadratic
#print axioms Paper60.Table1Row33.Plus.independent_samples
#print axioms Paper60.Table1Row33.Plus.sample_bound
#print axioms Paper60.Table1Row33.Plus.hecke_samples
#print axioms Paper60.Table1Row33.Minus.independent_samples
#print axioms Paper60.Table1Row33.Minus.sample_bound
#print axioms Paper60.Table1Row33.Minus.hecke_samples

-- Row 34 at level 72, prime 37
#print axioms Paper60.Row72Hecke.row34_of_frobenius_realization
#print axioms Paper60.Row72Hecke.delta_sq
#print axioms Paper60.Row72Hecke.T37X_plus
#print axioms Paper60.Row72Hecke.T37X_minus
#print axioms Paper60.Row72Hecke.row34_of_commute
#print axioms Paper60.Row72Hecke.descends_of_commute
#print axioms Paper60.Row72Hecke.deck_eq
#print axioms Paper60.Row72Hecke.DimX.finrank_SX_le
#print axioms Paper60.Row72Hecke.L72a.cuspGenerator_mem_iff
#print axioms Paper60.Row72Hecke.L72a.cusps
#print axioms Paper60.Row72Hecke.L72a.genus_H
#print axioms Paper60.Row72Hecke.Normality.isCoprime_A_S
#print axioms Paper60.Row72Hecke.Normality.commute_delta_of_commute_frobenius_pow
#print axioms Paper60.Row72Hecke.Normality.commute_of_frobenius_equivariant
#print axioms Paper60.Row72Hecke.Plus.hecke_cubic
#print axioms Paper60.Row72Hecke.Plus.independent_samples
#print axioms Paper60.Row72Hecke.Plus.sample_bound
#print axioms Paper60.Row72Hecke.Plus.hecke_samples
#print axioms Paper60.Row72Hecke.Minus.hecke_cube
#print axioms Paper60.Row72Hecke.Minus.independent_samples
#print axioms Paper60.Row72Hecke.Minus.sample_bound
#print axioms Paper60.Row72Hecke.Minus.hecke_samples

-- Row 37 at level 96, prime 5
#print axioms Paper60.Row96Hecke.Plus.hecke_square
#print axioms Paper60.Row96Hecke.Plus.independent_samples
#print axioms Paper60.Row96Hecke.Plus.sample_bound
#print axioms Paper60.Row96Hecke.Plus.hecke_samples
#print axioms Paper60.Row96Hecke.Minus.hecke_zero
#print axioms Paper60.Row96Hecke.Minus.independent_samples
#print axioms Paper60.Row96Hecke.Minus.sample_bound
#print axioms Paper60.Row96Hecke.Minus.hecke_samples
#print axioms Paper60.Row96Hecke.row37_of_frobenius_realization
#print axioms Paper60.Row96Hecke.T5X_sq_sub_four
#print axioms Paper60.Row96Hecke.T5X_plus
#print axioms Paper60.Row96Hecke.T5X_minus
#print axioms Paper60.Row96Hecke.DimX.finrank_SX_le

-- The remaining genus-nine base for Table 1 row 37
#print axioms Paper60.X0Aut.L96.k_genus
#print axioms Paper60.X0Aut.L96.modular_card
#print axioms Paper60.X0Aut.L96.card_aut_mem
#print axioms Paper60.X0Aut.L96.all_modular_iff
#print axioms Paper60.OpusBases.X96Inf.hstab
#print axioms Paper60.X0Aut.Trace96.trace_sq_ne_two
#print axioms Paper60.X0Aut.Trace96.free
#print axioms Paper60.X0Aut.Trace96.no_four
#print axioms Paper60.X0Aut.L96.card_cusps
#print axioms Paper60.X0Aut.L96.cusp_iff_fixed_four
#print axioms Paper60.X0Aut.L96.self_normalizing
#print axioms Paper60.X0Aut.L96.refined_orders
#print axioms Paper60.SectionEight.ThirtyFour.no_index_four_320
#print axioms Paper60.X0Aut.L96.core_card
#print axioms Paper60.X0Aut.L96.core_index
#print axioms Paper60.X0Aut.L96.translation_not_in_core
#print axioms Paper60.X0Aut.L96.fix_infinity
#print axioms Paper60.X0Aut.L96.modular_of_cusp_image
#print axioms Paper60.X0Aut.Five32.structure_of_five
#print axioms Paper60.X0Aut.Five32.no_five
#print axioms Paper60.X0Aut.L96.act_eq
#print axioms Paper60.X0Aut.L96.w_sq
#print axioms Paper60.X0Aut.L96.r_sq
#print axioms Paper60.X0Aut.L96.tb
#print axioms Paper60.X0Aut.L96.ar
#print axioms Paper60.X0Aut.L96.b_ne_a
#print axioms Paper60.X0Aut.L96.r_distinct
#print axioms Paper60.X0Aut.L96.fixed_half_is_cusp
#print axioms Paper60.X0Aut.L96.centralizer_half
#print axioms Paper60.X0Aut.L96.a_core
#print axioms Paper60.X0Aut.L96.conjugate_in_core
#print axioms Paper60.X0Aut.L96.core_no_five
#print axioms Paper60.X0Aut.L96.exclude_320
#print axioms Paper60.X0Aut.L96.final_pair
#print axioms Paper60.X0Aut.L96.infinity_index
#print axioms Paper60.X0Aut.L96.core_quotient_card
#print axioms Paper60.X0Aut.L96.signature_192
#print axioms Paper60.X0Aut.L96.cube_in_core
#print axioms Paper60.X0Aut.L96.six_fixed

-- Section 8(a), bounds for the compact curves X₀(N)
#print axioms Paper60.X0Batch.genus_of_checks
#print axioms Paper60.X0Batch.finite_aut
#print axioms Paper60.X0Batch.card_aut_le_hurwitz
#print axioms Paper60.X0Batch.card_aut_mul_le_of_fixed
#print axioms Paper60.X0Batch.modular_dvd_card_aut
#print axioms Paper60.X0Batch.full_of_card_eq
#print axioms Paper60.X0Batch.full_of_le

-- Levels 64 and 144, full groups
#print axioms Paper60.X0Batch.genus64
#print axioms Paper60.X0Batch.modular64
#print axioms Paper60.X0Batch.X0_64_full_aut
#print axioms Paper60.X0Batch.genus144
#print axioms Paper60.X0Batch.modular144
#print axioms Paper60.X0Batch.L144.orderOf_tAut
#print axioms Paper60.X0Batch.L144.tAut_x0
#print axioms Paper60.X0Batch.card_aut144_le
#print axioms Paper60.X0Batch.X0_144_full_aut

-- Level 128, two possible orders
#print axioms Paper60.X0Batch.genus128
#print axioms Paper60.X0Batch.modular128
#print axioms Paper60.X0Batch.X0_128_candidates
#print axioms Paper60.X0Batch.X0_128_full_of_card
#print axioms Paper60.X0Batch.X0_128_all_modular_iff

-- Section 8(a), genera and modular subgroup orders for the 37 levels
#print axioms Paper60.X0Batch.iotaStable35
#print axioms Paper60.X0Batch.wStar35
#print axioms Paper60.X0Batch.genus22
#print axioms Paper60.X0Batch.modular22
#print axioms Paper60.X0Batch.genus23
#print axioms Paper60.X0Batch.modular23
#print axioms Paper60.X0Batch.genus26
#print axioms Paper60.X0Batch.modular26
#print axioms Paper60.X0Batch.genus28
#print axioms Paper60.X0Batch.modular28
#print axioms Paper60.X0Batch.genus29
#print axioms Paper60.X0Batch.modular29
#print axioms Paper60.X0Batch.genus30
#print axioms Paper60.X0Batch.modular30
#print axioms Paper60.X0Batch.genus31
#print axioms Paper60.X0Batch.modular31
#print axioms Paper60.X0Batch.genus33
#print axioms Paper60.X0Batch.modular33
#print axioms Paper60.X0Batch.genus34
#print axioms Paper60.X0Batch.modular34
#print axioms Paper60.X0Batch.genus35
#print axioms Paper60.X0Batch.modular35
#print axioms Paper60.X0Batch.genus37
#print axioms Paper60.X0Batch.modular37
#print axioms Paper60.X0Batch.genus38
#print axioms Paper60.X0Batch.modular38
#print axioms Paper60.X0Batch.genus39
#print axioms Paper60.X0Batch.modular39
#print axioms Paper60.X0Batch.genus40
#print axioms Paper60.X0Batch.modular40
#print axioms Paper60.X0Batch.genus42
#print axioms Paper60.X0Batch.modular42
#print axioms Paper60.X0Batch.genus43
#print axioms Paper60.X0Batch.modular43
#print axioms Paper60.X0Batch.genus44
#print axioms Paper60.X0Batch.modular44
#print axioms Paper60.X0Batch.genus45
#print axioms Paper60.X0Batch.modular45
#print axioms Paper60.X0Batch.genus50
#print axioms Paper60.X0Batch.modular50
#print axioms Paper60.X0Batch.genus54
#print axioms Paper60.X0Batch.modular54
#print axioms Paper60.X0Batch.genus56
#print axioms Paper60.X0Batch.modular56
#print axioms Paper60.X0Batch.genus57
#print axioms Paper60.X0Batch.modular57
#print axioms Paper60.X0Batch.genus60
#print axioms Paper60.X0Batch.modular60
#print axioms Paper60.X0Batch.genus61
#print axioms Paper60.X0Batch.modular61
#print axioms Paper60.X0Batch.genus63
#print axioms Paper60.X0Batch.modular63
#print axioms Paper60.X0Batch.genus80
#print axioms Paper60.X0Batch.modular80
#print axioms Paper60.X0Batch.genus81
#print axioms Paper60.X0Batch.modular81
#print axioms Paper60.X0Batch.genus84
#print axioms Paper60.X0Batch.modular84
#print axioms Paper60.X0Batch.genus98
#print axioms Paper60.X0Batch.modular98
#print axioms Paper60.X0Batch.genus100
#print axioms Paper60.X0Batch.modular100
#print axioms Paper60.X0Batch.genus108
#print axioms Paper60.X0Batch.modular108
#print axioms Paper60.X0Batch.section8a_levels
#print axioms Paper60.X0Batch.section8aLevels_length
#print axioms Paper60.X0Batch.section8aLevels_nodup
#print axioms Paper60.X0Batch.section8a_genus_ge_two
#print axioms Paper60.X0Batch.section8a_holds
#print axioms Paper60.X0Batch.section8a_two_mul_le_of_nonmodular

-- Table 1 row 29, double cover of X₀(60)
#print axioms Paper60.X0Batch.Ramified60.Da_index
#print axioms Paper60.X0Batch.Ramified60.cuspGenerator_mem_iff
#print axioms Paper60.X0Batch.Ramified60.ramified_card
#print axioms Paper60.X0Batch.Ramified60.cusps
#print axioms Paper60.X0Batch.Ramified60.genus_H
#print axioms Paper60.X0Batch.Ramified60.base_genus
#print axioms Paper60.X0Batch.Ramified60.cover

-- Table 1 row 32, double cover of X₀(69)
#print axioms Paper60.X0Batch.Cover69.Da_index
#print axioms Paper60.X0Batch.Cover69.genus_H
#print axioms Paper60.X0Batch.Cover69.base_genus
#print axioms Paper60.X0Batch.Cover69.cover
#print axioms Paper60.X0Batch.Cover69.card_deckGroup
#print axioms Paper60.X0Batch.Cover69.deck_modular

-- Table 1 row 38, double cover of X₀(120)
#print axioms Paper60.X0Batch.Cover120.Da_index
#print axioms Paper60.X0Batch.Cover120.genus_H
#print axioms Paper60.X0Batch.Cover120.base_genus
#print axioms Paper60.X0Batch.Cover120.cover
#print axioms Paper60.X0Batch.Cover120.card_deckGroup
#print axioms Paper60.X0Batch.Cover120.deck_modular

-- Exact orders, coverings, candidate bounds and Hecke reductions in the two tables.
#print axioms Paper60.OpusFour.X0_128_full_aut
#print axioms Paper60.OpusFour.hurwitz_remark
#print axioms Paper60.OpusFour.table1_full
#print axioms Paper60.OpusFour.Table1Genera.table1_genus_modular
#print axioms Paper60.OpusFour.table2_status
#print axioms Paper60.OpusFour.table2_status_mask
#print axioms Paper60.OpusFour.table2_open
#print axioms Paper60.OpusFour.card_full
#print axioms Paper60.OpusFour.table2_row5_full
#print axioms Paper60.OpusFour.table2_row15_full
#print axioms Paper60.OpusFour.Row29.row29_of_frobenius_realization
#print axioms Paper60.OpusFour.Row15.row15_of_frobenius_realization
#print axioms Paper60.OpusFour.Row28.row28_of_frobenius_realization
#print axioms Paper60.OpusFour.Row38.row38_of_frobenius_realization
#print axioms Paper60.OpusFour.Row18.row18_of_frobenius_realization
#print axioms Paper60.OpusFour.Row32.row32_of_frobenius_realization
#print axioms Paper60.OpusFour.Row4.row4_of_frobenius_realization
#print axioms Paper60.OpusFour.Row7.row7_of_frobenius_realization
#print axioms Paper60.OpusFour.Row19.row19_of_frobenius_realization
#print axioms Paper60.OpusFour.UnramifiedDecks.row5_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row9_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row5_of_normal
#print axioms Paper60.OpusFour.UnramifiedDecks.row9_of_normal
#print axioms Paper60.OpusFour.TripleCovers.row6_of_normal
#print axioms Paper60.OpusFour.TripleCovers.row27_of_normal
#print axioms Paper60.OpusFour.IndexTwoDescent.all_modular_of_commute
#print axioms Paper60.OpusFour.Cover96.cover
#print axioms Paper60.OpusFour.Cover96.deck96_ne_one
#print axioms Paper60.OpusFour.Cover96.deck96_sq
#print axioms Paper60.OpusFour.Mobius.ncard_images_le
#print axioms Paper60.OpusFour.Mobius.images28
#print axioms Paper60.OpusFour.TgapBases.X0_120
#print axioms Paper60.OpusFour.Tgap.card_aut_mem_candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row27.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row14.genus_H
#print axioms Paper60.OpusFour.Mobius.ncard_images_le_reduction
#print axioms Paper60.OpusFour.Table1Tgap.table1_covered
#print axioms Paper60.OpusFour.Cover96.deck96_over
#print axioms Paper60.OpusFour.Cover96.deck96_isModular
#print axioms Paper60.OpusFour.IndexTwoDescent.deck_eq_one_or
#print axioms Paper60.OpusFour.IndexTwoDescent.deck_eq
#print axioms Paper60.OpusFour.Ramified26.genus_H
#print axioms Paper60.OpusFour.Ramified26.base_genus
#print axioms Paper60.OpusFour.Ramified26.cover
#print axioms Paper60.OpusFour.Ramified28.genus_H
#print axioms Paper60.OpusFour.Ramified28.base_genus
#print axioms Paper60.OpusFour.Ramified28.cover
#print axioms Paper60.OpusFour.Ramified40.genus_H
#print axioms Paper60.OpusFour.Ramified40.base_genus
#print axioms Paper60.OpusFour.Ramified40.cover
#print axioms Paper60.OpusFour.Ramified44.genus_H
#print axioms Paper60.OpusFour.Ramified44.base_genus
#print axioms Paper60.OpusFour.Ramified44.cover
#print axioms Paper60.OpusFour.Row15.delta_sq
#print axioms Paper60.OpusFour.Row15.hecke13
#print axioms Paper60.OpusFour.Row15.row15_of_commute
#print axioms Paper60.OpusFour.Row15.deck_eq
#print axioms Paper60.OpusFour.Row15.T13X_plus
#print axioms Paper60.OpusFour.Row15.T13X_minus
#print axioms Paper60.OpusFour.Row18.delta_sq
#print axioms Paper60.OpusFour.Row18.hecke5
#print axioms Paper60.OpusFour.Row18.row18_of_commute
#print axioms Paper60.OpusFour.Row18.deck_eq
#print axioms Paper60.OpusFour.Row18.T5X_plus
#print axioms Paper60.OpusFour.Row18.T5X_minus
#print axioms Paper60.OpusFour.Row28.delta_sq
#print axioms Paper60.OpusFour.Row28.hecke19
#print axioms Paper60.OpusFour.Row28.row28_of_commute
#print axioms Paper60.OpusFour.Row28.deck_eq
#print axioms Paper60.OpusFour.Row28.T19X_plus
#print axioms Paper60.OpusFour.Row28.T19X_minus
#print axioms Paper60.OpusFour.Row29.delta_sq
#print axioms Paper60.OpusFour.Row29.hecke13
#print axioms Paper60.OpusFour.Row29.row29_of_commute
#print axioms Paper60.OpusFour.Row29.deck_eq
#print axioms Paper60.OpusFour.Row29.T13X_plus
#print axioms Paper60.OpusFour.Row29.T13X_minus
#print axioms Paper60.OpusFour.Row32.row32_of_commute
#print axioms Paper60.OpusFour.Row32.deck_eq
#print axioms Paper60.OpusFour.Row38.delta_sq
#print axioms Paper60.OpusFour.Row38.hecke13
#print axioms Paper60.OpusFour.Row38.row38_of_commute
#print axioms Paper60.OpusFour.Row38.deck_eq
#print axioms Paper60.OpusFour.Row38.T13X_plus
#print axioms Paper60.OpusFour.Row38.T13X_minus
#print axioms Paper60.OpusFour.Table1Mask.T1Row3.genus_H
#print axioms Paper60.OpusFour.Table1Mask.T1Row3.base_genus
#print axioms Paper60.OpusFour.Table1Mask.T1Row3.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row3.candidates
#print axioms Paper60.OpusFour.Table1Mask.T1Row5.genus_H
#print axioms Paper60.OpusFour.Table1Mask.T1Row5.base_genus
#print axioms Paper60.OpusFour.Table1Mask.T1Row5.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row5.candidates
#print axioms Paper60.OpusFour.Table1Mask.T1Row9.genus_H
#print axioms Paper60.OpusFour.Table1Mask.T1Row9.base_genus
#print axioms Paper60.OpusFour.Table1Mask.T1Row9.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row9.candidates
#print axioms Paper60.OpusFour.Table1Mask.T1Row12.genus_H
#print axioms Paper60.OpusFour.Table1Mask.T1Row12.base_genus
#print axioms Paper60.OpusFour.Table1Mask.T1Row12.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row12.candidates
#print axioms Paper60.OpusFour.Table1Mask.T1Row14.base_genus
#print axioms Paper60.OpusFour.Table1Mask.T1Row14.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row14.candidates
#print axioms Paper60.OpusFour.Table1Mask.T1Row30.genus_H
#print axioms Paper60.OpusFour.Table1Mask.T1Row30.base_genus
#print axioms Paper60.OpusFour.Table1Mask.T1Row30.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row30.candidates
#print axioms Paper60.OpusFour.Table1Row1Genus.genus_H
#print axioms Paper60.OpusFour.Table1Row1Genus.base_genus
#print axioms Paper60.OpusFour.Table1Row1Genus.cover
#print axioms Paper60.OpusFour.Table1Row2Genus.genus_H
#print axioms Paper60.OpusFour.Table1Row2Genus.base_genus
#print axioms Paper60.OpusFour.Table1Row2Genus.cover
#print axioms Paper60.OpusFour.Table1Tgap.Row6.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row16.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row21.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row22.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row23.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row27.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row33.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row34.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row37.candidates
#print axioms Paper60.OpusFour.table2_row5_candidates
#print axioms Paper60.OpusFour.table2_row14_candidates
#print axioms Paper60.OpusFour.table2_row15_candidates
#print axioms Paper60.OpusFour.table2_row18_candidates
#print axioms Paper60.OpusFour.table2_row19_candidates
#print axioms Paper60.OpusFour.table2_row20_candidates
#print axioms Paper60.OpusFour.table2_row26_candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row7.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row7.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row7.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row7.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row10.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row10.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row10.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row10.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row11.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row11.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row11.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row11.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row12.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row12.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row12.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row12.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row22.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row22.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row22.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row22.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row23.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row23.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row23.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row23.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row25.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row25.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row25.cover
#print axioms Paper60.OpusFour.Table2Mask.T2Row25.candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row27.genus_H
#print axioms Paper60.OpusFour.Table2Mask.T2Row27.base_genus
#print axioms Paper60.OpusFour.Table2Mask.T2Row27.candidates
#print axioms Paper60.OpusFour.Table2Row13.genus_H
#print axioms Paper60.OpusFour.Table2Row13.base_genus
#print axioms Paper60.OpusFour.Table2Row13.cover
#print axioms Paper60.OpusFour.Table2Row14.genus_H
#print axioms Paper60.OpusFour.Table2Row14.base_genus
#print axioms Paper60.OpusFour.Table2Row14.cover
#print axioms Paper60.OpusFour.Table2Row15.genus_H
#print axioms Paper60.OpusFour.Table2Row15.base_genus
#print axioms Paper60.OpusFour.Table2Row15.cover
#print axioms Paper60.OpusFour.Table2Row17.genus_H
#print axioms Paper60.OpusFour.Table2Row17.base_genus
#print axioms Paper60.OpusFour.Table2Row17.cover
#print axioms Paper60.OpusFour.Table2Row18.genus_H
#print axioms Paper60.OpusFour.Table2Row18.base_genus
#print axioms Paper60.OpusFour.Table2Row18.cover
#print axioms Paper60.OpusFour.Table2Row19.genus_H
#print axioms Paper60.OpusFour.Table2Row19.base_genus
#print axioms Paper60.OpusFour.Table2Row19.cover
#print axioms Paper60.OpusFour.Table2Row2.genus_H
#print axioms Paper60.OpusFour.Table2Row2.base_genus
#print axioms Paper60.OpusFour.Table2Row2.cover
#print axioms Paper60.OpusFour.Table2Row20.genus_H
#print axioms Paper60.OpusFour.Table2Row20.base_genus
#print axioms Paper60.OpusFour.Table2Row20.cover
#print axioms Paper60.OpusFour.Table2Row24.genus_H
#print axioms Paper60.OpusFour.Table2Row24.base_genus
#print axioms Paper60.OpusFour.Table2Row24.cover
#print axioms Paper60.OpusFour.Table2Row26.genus_H
#print axioms Paper60.OpusFour.Table2Row26.base_genus
#print axioms Paper60.OpusFour.Table2Row26.cover
#print axioms Paper60.OpusFour.Table2Row5.genus_H
#print axioms Paper60.OpusFour.Table2Row5.base_genus
#print axioms Paper60.OpusFour.Table2Row5.cover
#print axioms Paper60.OpusFour.Table2Row9.genus_H
#print axioms Paper60.OpusFour.Table2Row9.base_genus
#print axioms Paper60.OpusFour.Table2Row9.cover
#print axioms Paper60.OpusFour.table2_row13_candidates
#print axioms Paper60.OpusFour.table2_row24_candidates
#print axioms Paper60.OpusFour.table2_row2_candidates
#print axioms Paper60.OpusFour.table2_row9_candidates
#print axioms Paper60.OpusFour.table2_row17_candidates
#print axioms Paper60.OpusFour.TgapBases.X0_69
#print axioms Paper60.OpusFour.TgapBases.X0_120_strict
#print axioms Paper60.OpusFour.TgapTable.X0_30
#print axioms Paper60.OpusFour.TgapTable.X0_33
#print axioms Paper60.OpusFour.TgapTable.X0_34
#print axioms Paper60.OpusFour.TgapTable.X0_35
#print axioms Paper60.OpusFour.TgapTable.X0_38
#print axioms Paper60.OpusFour.TgapTable.X0_39
#print axioms Paper60.OpusFour.TgapTable.X0_43
#print axioms Paper60.OpusFour.TgapTable.X0_44
#print axioms Paper60.OpusFour.TgapTable.X0_45
#print axioms Paper60.OpusFour.TgapTable.X0_54
#print axioms Paper60.OpusFour.TgapTable.X0_57
#print axioms Paper60.OpusFour.TgapTable.X0_61
#print axioms Paper60.OpusFour.TgapTable.X0_80
#print axioms Paper60.OpusFour.TgapTable.X0_81
#print axioms Paper60.OpusFour.TgapTable.X0_84
#print axioms Paper60.OpusFour.TgapTable.X0_98
#print axioms Paper60.OpusFour.TgapTable.X0_100
#print axioms Paper60.OpusFour.TgapTable.X0_40
#print axioms Paper60.OpusFour.TgapTable.X0_42
#print axioms Paper60.OpusFour.TgapTable.X0_56
#print axioms Paper60.OpusFour.TgapTable.X0_60
#print axioms Paper60.OpusFour.Unramified120.genus_H
#print axioms Paper60.OpusFour.Unramified120.base_genus
#print axioms Paper60.OpusFour.Unramified120.cover
#print axioms Paper60.OpusFour.Unramified42.genus_H
#print axioms Paper60.OpusFour.Unramified42.base_genus
#print axioms Paper60.OpusFour.Unramified42.cover
#print axioms Paper60.OpusFour.Unramified56.genus_H
#print axioms Paper60.OpusFour.Unramified56.base_genus
#print axioms Paper60.OpusFour.Unramified56.cover
#print axioms Paper60.OpusFour.UnramifiedDecks.deck_of_unramified
#print axioms Paper60.OpusFour.X128.card_aut_ne_384
#print axioms Paper60.OpusFour.X0_128_card_aut
#print axioms Paper60.OpusFour.X0_128_all_modular

-- Ordinary bases, descent, stabilizers and table entries.
#print axioms Paper60.OpusBases.Bases.table1_row15_of_commute
#print axioms Paper60.OpusBases.Bases.table1_row6_of_normal
#print axioms Paper60.OpusBases.Branch.card_algEquiv_le
#print axioms Paper60.OpusBases.Deck96Conj.conj_SL
#print axioms Paper60.OpusBases.Deck96Conj.deck96_ne_half
#print axioms Paper60.OpusBases.Deck96Conj.fricke_conj_deck
#print axioms Paper60.OpusBases.Deck96Conj.not_normal
#print axioms Paper60.OpusBases.Descent96.card_centralizer_le
#print axioms Paper60.OpusBases.Descent96.descends_of_commute
#print axioms Paper60.OpusBases.Descent96.fibre
#print axioms Paper60.OpusBases.Descent96.over_eq
#print axioms Paper60.OpusBases.H23.X0_23_full_aut
#print axioms Paper60.OpusBases.H23.model_relation
#print axioms Paper60.OpusBases.H23.relation_values
#print axioms Paper60.OpusBases.Hyper.adjoin_eq_top_of_genus
#print axioms Paper60.OpusBases.Hyper.card_fieldAut_le_of_model
#print axioms Paper60.OpusBases.Hyper.full_of_model
#print axioms Paper60.OpusBases.L22.X0_22_full_aut
#print axioms Paper60.OpusBases.L22.model_relation
#print axioms Paper60.OpusBases.L22.relation_values
#print axioms Paper60.OpusBases.L28.X0_28_full_aut
#print axioms Paper60.OpusBases.L28.model_relation
#print axioms Paper60.OpusBases.L28.relation_values
#print axioms Paper60.OpusBases.Level40.X0_40_all_modular
#print axioms Paper60.OpusBases.Level40.X0_40_full_aut
#print axioms Paper60.OpusBases.Level40.adjoin_eq_top_of_genus
#print axioms Paper60.OpusBases.Level40.card_fieldAut_le
#print axioms Paper60.OpusBases.Level40.conic_values
#print axioms Paper60.OpusBases.Level40.model_relation
#print axioms Paper60.OpusBases.Level40.plus_char_top
#print axioms Paper60.OpusBases.Level40.relForm_eq_zero
#print axioms Paper60.OpusBases.Level40.rel_check
#print axioms Paper60.OpusBases.Level40.relation_values
#print axioms Paper60.OpusBases.Lift.exists_lift
#print axioms Paper60.OpusBases.Lift.ncard_images_le_of_split
#print axioms Paper60.OpusBases.Lift.stabCountF_map
#print axioms Paper60.OpusBases.O30.X0_30_full_aut
#print axioms Paper60.OpusBases.O30.model_relation
#print axioms Paper60.OpusBases.O30.relation_values
#print axioms Paper60.OpusBases.O33.X0_33_full_aut
#print axioms Paper60.OpusBases.O33.model_relation
#print axioms Paper60.OpusBases.O33.relation_values
#print axioms Paper60.OpusBases.O35.X0_35_full_aut
#print axioms Paper60.OpusBases.O35.model_relation
#print axioms Paper60.OpusBases.O35.relation_values
#print axioms Paper60.OpusBases.Octic40.conic
#print axioms Paper60.OpusBases.Octic40.count
#print axioms Paper60.OpusBases.Octic40.images_bound
#print axioms Paper60.OpusBases.Octic40.lift_bound
#print axioms Paper60.OpusBases.Octic40.roots_ok
#print axioms Paper60.OpusBases.Octic40.stab
#print axioms Paper60.OpusBases.S26.card_fieldAut_le
#print axioms Paper60.OpusBases.S26.full_of_relation
#print axioms Paper60.OpusBases.S26.squarefree
#print axioms Paper60.OpusBases.S26.stab
#print axioms Paper60.OpusBases.S29.card_fieldAut_le
#print axioms Paper60.OpusBases.S29.full_of_relation
#print axioms Paper60.OpusBases.S29.squarefree
#print axioms Paper60.OpusBases.S29.stab
#print axioms Paper60.OpusBases.S31.card_fieldAut_le
#print axioms Paper60.OpusBases.S31.full_of_relation
#print axioms Paper60.OpusBases.S31.squarefree
#print axioms Paper60.OpusBases.S31.stab
#print axioms Paper60.OpusBases.S50.card_fieldAut_le
#print axioms Paper60.OpusBases.S50.full_of_relation
#print axioms Paper60.OpusBases.S50.squarefree
#print axioms Paper60.OpusBases.S50.stab
#print axioms Paper60.OpusBases.Sig96.ramificationIdx_mem
#print axioms Paper60.OpusBases.StabIndex.card_ne
#print axioms Paper60.OpusBases.StabIndex.card_stab
#print axioms Paper60.OpusBases.T1Row12Cusp.candidates'
#print axioms Paper60.OpusBases.T1Row12Cusp.conj_mem
#print axioms Paper60.OpusBases.T1Row12Cusp.orderOf_uAut
#print axioms Paper60.OpusBases.T1Row12Cusp.uAut_x0
#print axioms Paper60.OpusBases.T2Row11.g_mem
#print axioms Paper60.OpusBases.T2Row11.orderOf_u
#print axioms Paper60.OpusBases.T2Row11.table2_row11_full
#print axioms Paper60.OpusBases.T2Row11.u_fixed
#print axioms Paper60.OpusBases.T2Row12.g_mem
#print axioms Paper60.OpusBases.T2Row12.orderOf_u
#print axioms Paper60.OpusBases.T2Row12.table2_row12_full
#print axioms Paper60.OpusBases.T2Row12.u_fixed
#print axioms Paper60.OpusBases.T2Row17.orderOf_tAut
#print axioms Paper60.OpusBases.T2Row17.tAut_x0
#print axioms Paper60.OpusBases.T2Row17Inf.candidates'
#print axioms Paper60.OpusBases.T2Row17Inf.fix_inf
#print axioms Paper60.OpusBases.T2Row17Inf.hstab
#print axioms Paper60.OpusBases.T2Row18.orderOf_tAut
#print axioms Paper60.OpusBases.T2Row18.tAut_x0
#print axioms Paper60.OpusBases.T2Row18Inf.candidates'
#print axioms Paper60.OpusBases.T2Row18Inf.fix_inf
#print axioms Paper60.OpusBases.T2Row18Inf.hstab
#print axioms Paper60.OpusBases.T2Row19.orderOf_tAut
#print axioms Paper60.OpusBases.T2Row19.tAut_x0
#print axioms Paper60.OpusBases.T2Row19Inf.candidates'
#print axioms Paper60.OpusBases.T2Row19Inf.fix_inf
#print axioms Paper60.OpusBases.T2Row19Inf.hstab
#print axioms Paper60.OpusBases.T2Row2.card_ne_240
#print axioms Paper60.OpusBases.T2Row2.g_mem
#print axioms Paper60.OpusBases.T2Row2.orderOf_u
#print axioms Paper60.OpusBases.T2Row2.table2_row2_full
#print axioms Paper60.OpusBases.T2Row2.u_fixed
#print axioms Paper60.OpusBases.T2Row20.orderOf_tAut
#print axioms Paper60.OpusBases.T2Row20.tAut_x0
#print axioms Paper60.OpusBases.T2Row20Inf.candidates'
#print axioms Paper60.OpusBases.T2Row20Inf.fix_inf
#print axioms Paper60.OpusBases.T2Row20Inf.hstab
#print axioms Paper60.OpusBases.T2Row22Core.fix_eq
#print axioms Paper60.OpusBases.T2Row22Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row22Cusp.conj_mem
#print axioms Paper60.OpusBases.T2Row22Cusp.orderOf_uAut
#print axioms Paper60.OpusBases.T2Row22Cusp.uAut_x0
#print axioms Paper60.OpusBases.T2Row22Hstab.card_ne_1344'
#print axioms Paper60.OpusBases.T2Row22Hstab.hstab
#print axioms Paper60.OpusBases.T2Row22Hstab.table2_row22_full
#print axioms Paper60.OpusBases.T2Row22Stab.card_S
#print axioms Paper60.OpusBases.T2Row22Stab.card_ne_1344
#print axioms Paper60.OpusBases.T2Row22Stab.table2_row22_full_of_stab
#print axioms Paper60.OpusBases.T2Row23Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row23Cusp.conj_mem
#print axioms Paper60.OpusBases.T2Row23Cusp.orderOf_uAut
#print axioms Paper60.OpusBases.T2Row23Cusp.uAut_x0
#print axioms Paper60.OpusBases.T2Row24.card_ne_top
#print axioms Paper60.OpusBases.T2Row24.orderOf_tAut
#print axioms Paper60.OpusBases.T2Row24.tAut_x0
#print axioms Paper60.OpusBases.T2Row24.table2_row24_full
#print axioms Paper60.OpusBases.T2Row25Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row25Cusp.conj_mem
#print axioms Paper60.OpusBases.T2Row25Cusp.orderOf_uAut
#print axioms Paper60.OpusBases.T2Row25Cusp.uAut_x0
#print axioms Paper60.OpusBases.T2Row26.card_ne_top
#print axioms Paper60.OpusBases.T2Row26.orderOf_tAut
#print axioms Paper60.OpusBases.T2Row26.tAut_x0
#print axioms Paper60.OpusBases.T2Row26.table2_row26_full
#print axioms Paper60.OpusBases.T2Row27Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row27Cusp.conj_mem
#print axioms Paper60.OpusBases.T2Row27Cusp.orderOf_uAut
#print axioms Paper60.OpusBases.T2Row27Cusp.uAut_x0
#print axioms Paper60.OpusBases.T2Row7.conj_mem
#print axioms Paper60.OpusBases.T2Row7.orderOf_uAut
#print axioms Paper60.OpusBases.T2Row7.table2_row7_full
#print axioms Paper60.OpusBases.T2Row7.uAut_x0
#print axioms Paper60.OpusBases.X120T.orderOf_tAut
#print axioms Paper60.OpusBases.X120T.tAut_x0
#print axioms Paper60.OpusBases.X42W.conj_mem
#print axioms Paper60.OpusBases.X42W.orderOf_uW
#print axioms Paper60.OpusBases.X42W.uW_fixed
#print axioms Paper60.OpusBases.X56T.orderOf_tAut
#print axioms Paper60.OpusBases.X56T.tAut_x0
#print axioms Paper60.OpusBases.X60T.orderOf_tAut
#print axioms Paper60.OpusBases.X60T.tAut_x0
#print axioms Paper60.OpusBases.X96T.orderOf_tAut
#print axioms Paper60.OpusBases.X96T.tAut_x0
#print axioms Paper60.OpusBases.card_table2ProvedRows
#print axioms Paper60.OpusBases.table2_analytic_orders
#print axioms Paper60.OpusBases.X42.full42
#print axioms Paper60.OpusBases.X42.card_aut
#print axioms Paper60.OpusBases.X42.field_bound
#print axioms Paper60.OpusBases.X42.discLabel_eq
#print axioms Paper60.OpusBases.X42.scalar_of_kernelLabel_eq
#print axioms Paper60.OpusBases.X42.ratio_mem
#print axioms Paper60.OpusBases.X42.y_quadrics
#print axioms Paper60.OpusBases.X42.table1_row18_of_commute
#print axioms Paper60.OpusBases.X56.full56
#print axioms Paper60.OpusBases.X56.card_aut
#print axioms Paper60.OpusBases.X56.field_bound
#print axioms Paper60.OpusBases.X56.discLabel_eq
#print axioms Paper60.OpusBases.X56.scalar_of_kernelLabel_eq
#print axioms Paper60.OpusBases.X56.ratio_mem
#print axioms Paper60.OpusBases.X56.y_quadrics
#print axioms Paper60.OpusBases.X56.table1_row28_of_commute
#print axioms Paper60.OpusBases.After56.W26.X0_26_full_aut
#print axioms Paper60.OpusBases.After56.W26.relation_values
#print axioms Paper60.OpusBases.After56.W26.model_relation
#print axioms Paper60.OpusBases.After56.W50.X0_50_full_aut
#print axioms Paper60.OpusBases.After56.W50.relation_values
#print axioms Paper60.OpusBases.After56.W50.model_relation
#print axioms Paper60.OpusBases.After56.W39.X0_39_full_aut
#print axioms Paper60.OpusBases.After56.W39.relation_values
#print axioms Paper60.OpusBases.After56.W39.model_relation
#print axioms Paper60.OpusBases.After56.full60_of_lt
#print axioms Paper60.OpusBases.After56.full60_of_field_lt
#print axioms Paper60.OpusBases.After56.full57_of_field_lt
#print axioms Paper60.OpusBases.After56.full34_of_field_lt
#print axioms Paper60.OpusBases.After56.full39_of_field_lt
#print axioms Paper60.OpusBases.After56.full43_of_field_lt
#print axioms Paper60.OpusBases.After56.full45_of_field_lt
#print axioms Paper60.OpusBases.After56.table1_row4_of_frobenius_realization
#print axioms Paper60.OpusBases.After56.table1_row5_of_normal
#print axioms Paper60.OpusBases.After56.table1_row29_of_full60

-- Trigonal curves at levels 28, 38, 44, 54 and 81, and the plane quartic at 45.
#print axioms Paper60.OpusBases.X81.full81
#print axioms Paper60.OpusBases.X54.full54
#print axioms Paper60.OpusBases.T1R6.table1_row6_full_aut
#print axioms Paper60.OpusBases.T1R7.table1_row7_full_aut
#print axioms Paper60.OpusBases.X45.full45
#print axioms Paper60.OpusBases.X38.full38
#print axioms Paper60.OpusBases.X44.full44
#print axioms Paper60.OpusBases.X38.Bidegree.card_le
#print axioms Paper60.OpusBases.Genus4.segre
#print axioms Paper60.OpusBases.Genus4.ruling
#print axioms Paper60.OpusBases.Genus4.card_le_cone7
#print axioms Paper60.OpusBases.Genus4.card_le_bicyclic
#print axioms Paper60.OpusBases.Genus4.card_le_bicyclic_gen
#print axioms Paper60.OpusBases.Genus4.root_of_transform
#print axioms Paper60.OpusBases.X38.cubic_r_independent
#print axioms Paper60.OpusBases.X44.cubic_r_independent
#print axioms Paper60.OpusBases.T1R7.card_aut_le_eight

-- Weight-two canonical coordinates (W2) and X₀(29), X₀(31), X₀(60), X₀(61), Table 1 rows 4, 5, 29;
-- X₀(96) by the canonical grid model (Codex).
#print axioms Paper60.OpusBases.X60.full60
#print axioms Paper60.OpusBases.X60.field_bound
#print axioms Paper60.OpusBases.X60.table1_row29
#print axioms Paper60.OpusBases.W2.canonical_coordinates
#print axioms Paper60.OpusBases.W2.dvd_order_add_one
#print axioms Paper60.OpusBases.W2.lift_independence_on
#print axioms Paper60.OpusBases.W2.HasValOn.eq_zero
#print axioms Paper60.OpusBases.W2.HasValOn.ratioK
#print axioms Paper60.OpusBases.W2.rho_notMem_range
#print axioms Paper60.OpusBases.W29.X0_29_full_aut
#print axioms Paper60.OpusBases.W31.X0_31_full_aut
#print axioms Paper60.OpusBases.X61.full61
#print axioms Paper60.OpusBases.X61.field_bound
#print axioms Paper60.OpusBases.T1R4.table1_row4_full_aut
#print axioms Paper60.OpusBases.T1R5.table1_row5_full_aut
#print axioms Paper60.X0Aut.X0_96_full_aut
#print axioms Paper60.X0Aut.Grid96.cube_trivial
#print axioms Paper60.X0Aut.L96.exclude_192
#print axioms Paper60.X0Aut.L96.core_involution_of_overgroup

-- X₀(43): plane quartic, unique homology centre (W2 coordinates, Brandt thetas).
#print axioms Paper60.OpusBases.X43.full43
#print axioms Paper60.OpusBases.X43.field_bound

-- X₀(34): plane quartic, three homology centres (W2 coordinates, Eichler-order thetas).
#print axioms Paper60.OpusBases.X34.full34
#print axioms Paper60.OpusBases.X34.field_bound

-- X₀(57): net of three quadrics in genus five (W2 coordinates, Eichler-order thetas).
#print axioms Paper60.OpusBases.X57.full57
#print axioms Paper60.OpusBases.X57.field_bound

-- Table 1 row 3: X_Δ(25), order-5 character forms, no-swap lemma.
#print axioms Paper60.OpusBases.T1R3.table1_row3_full_aut
#print axioms Paper60.OpusBases.T1R3.field_bound

-- X₀(100): sextic del Pezzo surface, toric coordinates (DP6).
#print axioms Paper60.OpusBases.X100.full100
#print axioms Paper60.OpusBases.X100.field_bound
#print axioms Paper60.OpusBases.DP6.classify

-- X₀(80): the same surface argument (DP6), torus kernel of order 4.
#print axioms Paper60.OpusBases.X80.full80
#print axioms Paper60.OpusBases.X80.field_bound

-- X₀(98): singular sextic del Pezzo, weight-one Eisenstein products for 49a, four flag points.
#print axioms Paper60.OpusBases.X98.full98
#print axioms Paper60.OpusBases.X98.field_bound

-- Table 1 row 12: X_Δ(36), toric sextic del Pezzo over ℚ(√−3) (DP6), torus kernel of order 3.
#print axioms Paper60.OpusBases.T1R12.table1_row12_full_aut
#print axioms Paper60.OpusBases.T1R12.field_bound

-- Table 1 row 27: X_Δ(54), Sylow argument and two genus-2 quotients, descent to X₀(54).
#print axioms Paper60.OpusBases.T1R27.table1_row27_full_aut
#print axioms Paper60.OpusBases.T1R27.field_bound
#print axioms Paper60.OpusBases.T1R27.bound_of_normal
-- Table 1 row 9: X_Δ(31), quintic del Pezzo; skew Pfaffian structure, five points, pentagon invariant 19/49 vs 19/25.
#print axioms Paper60.OpusBases.T1R9.table1_row9_full_aut
#print axioms Paper60.OpusBases.T1R9.field_bound
-- Table 1 row 19: X_Δ(44), Hecke tests at 3 on S₂(Γ_Δ(44)) (endpoint in companions/ogg-port/CheckTable1Row19.lean).
#print axioms Paper60.OpusBases.T1R19.cusp_tests
-- X₀(84) (Codex): Hecke certificate for T₁₀₇ (trace 96); the endpoint Paper60.X84.full84 is in companions/ogg-port/Check84.lean.
#print axioms Paper60.X84Hecke.trace_T
#print axioms Paper60.X84Hecke.ann_T
#print axioms Paper60.X84Hecke.poly_T
-- X₀(69) forms (basis of S₂(Γ₀(69)) with coefficients to q³⁰⁰) and Table 1 row 32 Hecke tests at 11 (endpoint, conditional on X₀(69), in companions/ogg-port/CheckTable1Row32.lean).
#print axioms Paper60.OpusBases.X69.base_independent
#print axioms Paper60.OpusBases.X69.coeff_base
#print axioms Paper60.OpusBases.X69.y_independent
#print axioms Paper60.OpusBases.T1R32.cusp_tests
