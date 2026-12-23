import CoeffRingHom
import Value
import Descent
import Level
import MarkedBijection
import MarkedField
import MarkedFieldFricke
import MarkedFieldBar
import FibreDefs
import ReduceInj
import FibreReduction
import FibreTorsionField
import FibreRed
import FibreMain
import FibreActions
import FibreDiamond
import FibreExcept
import FibreFieldR
import FibreE1728
import FibreRadHelpers
import FibreE0
import FibreExcCoeff
import FibreForget
import FibreForgetFibre
import FibreE1728Main
import FibreE0Main
import FibreExcEquiv
import FibreUnramified
import FibreLocus
import FibreExcForget
import FibreLevelOne
import FibreExceptional
import FibreFinite
import FibreAut
import FibreIsoClasses
import FibreIsoEquiv
import FibreLevelOneGalois
import FibreLevelOneIso
import FibreIsoForget
import FibreDegree

/-! Axiom reports for the finite-fibre and marked-field modules (Claude): every `#print axioms`
line of their sources, collected in one file. -/

#print axioms Paper60.Descent.value_main
#print axioms Paper60.Descent.coeffMap_weberSeries
#print axioms Paper60.Descent.diamond_coeffMap_weber
#print axioms Paper60.Descent.arithmetic_descent
#print axioms Paper60.Descent.diamondAutHBar_eq_one_of_mem
#print axioms Paper60.Descent.rho_inclBar
#print axioms Paper60.Descent.marked_descent
#print axioms Paper60.Descent.marked_bijection
#print axioms Paper60.Descent.generic_marked_bijection
#print axioms Paper60.Descent.orbitPoly_eq_of_orb_eq
#print axioms Paper60.Descent.mem_orbitField_iff
#print axioms Paper60.Descent.exists_twisted_orbit_coeff
#print axioms Paper60.Descent.isGalois_baseJ
#print axioms Paper60.Descent.generic_marked_field
#print axioms Paper60.Descent.mem_twistedInvariants_iff_fricke
#print axioms Paper60.Descent.mem_map_twistedInvariants_iff_fricke
#print axioms Paper60.Descent.exists_fricke_preimage_j
#print axioms Paper60.Descent.adjoin_rational_eq_top
#print axioms Paper60.Descent.adjoin_twistedInvariants_eq_top
#print axioms Paper60.Descent.fieldRange_eq_adjoin_twisted
#print axioms Paper60.Descent.generic_marked_field_bar
#print axioms Paper60.Descent.exists_addOrderOf_generic
#print axioms Paper60.Descent.twisted_generation
#print axioms Paper60.Descent.orbitCoeff_spec
#print axioms Paper60.Descent.markingPoly_injective
#print axioms Paper60.Descent.orbitPolyW_map
#print axioms Paper60.Descent.exists_orbitPolyW_reduce
#print axioms Paper60.Descent.tM_finiteDimensional_isGalois
#print axioms Paper60.Descent.exists_place_over
#print axioms Paper60.Descent.place_isRational
#print axioms Paper60.Descent.evalAt_restrictAlong
#print axioms Paper60.Descent.isRational_restrictAlong
#print axioms Paper60.Descent.exists_red_all
#print axioms Paper60.Descent.exists_red
#print axioms Paper60.Descent.finite_fibre_spec
#print axioms Paper60.Descent.finite_fibre
#print axioms Paper60.Descent.specializes_unique
#print axioms Paper60.Descent.exists_galTransport
#print axioms Paper60.Descent.galois_isOver
#print axioms Paper60.Descent.finite_fibre_galois
#print axioms Paper60.Descent.diamond_shiftCoeff
#print axioms Paper60.Descent.finite_fibre_shift
#print axioms Paper60.Descent.finite_fibre_diamond
#print axioms Paper60.Descent.exists_scaleAut
#print axioms Paper60.Descent.exceptional_stabilizer_zero
#print axioms Paper60.Descent.exceptional_stabilizer_1728
#print axioms Paper60.Descent.tR_finiteDimensional_isGalois
#print axioms Paper60.Descent.exists_place_overR
#print axioms Paper60.Descent.model1728_eq
#print axioms Paper60.Descent.exists_red1728
#print axioms Paper60.Descent.embedding_isIntegralR
#print axioms Paper60.Descent.algHom_eq_of_coeff
#print axioms Paper60.Descent.markingUnit_mk
#print axioms Paper60.Descent.model0_eq
#print axioms Paper60.Descent.exists_red0
#print axioms Paper60.Descent.vcYInv_sigma0
#print axioms Paper60.Descent.sqPoly_prod
#print axioms Paper60.Descent.cubePoly_prod
#print axioms Paper60.Descent.exists_mem_orb_of_powMarkPoly_eq
#print axioms Paper60.Descent.excPoly1728_map_hom
#print axioms Paper60.Descent.excPoly0_map_hom
#print axioms Paper60.Descent.exc1728_spec
#print axioms Paper60.Descent.exc0_spec
#print axioms Paper60.Descent.exists_markedEmb
#print axioms Paper60.Descent.generic_forget
#print axioms Paper60.Descent.orbitPoly_dvd_of_le
#print axioms Paper60.Descent.markedEmb_MF
#print axioms Paper60.Descent.forgetBar_isIntegral
#print axioms Paper60.Descent.forget_fibre
#print axioms Paper60.Descent.forget_fibre_map
#print axioms Paper60.Descent.fibre_1728_core
#print axioms Paper60.Descent.fibre_0_core
#print axioms Paper60.Descent.exists_galTransport_self
#print axioms Paper60.Descent.galois_fix_excPoly
#print axioms Paper60.Descent.diamond_excPoly
#print axioms Paper60.Descent.fibre_1728_equivariant
#print axioms Paper60.Descent.fibre_0_equivariant
#print axioms Paper60.Descent.finite_fibre_unramified
#print axioms Paper60.Descent.Eex1728_j
#print axioms Paper60.Descent.Eex0_j
#print axioms Paper60.Descent.finite_locus_equivariant
#print axioms Paper60.Descent.forget_1728_of
#print axioms Paper60.Descent.forget_0_of
#print axioms Paper60.Descent.forget_exceptional
#print axioms Paper60.Descent.exists_levelOne_equiv
#print axioms Paper60.Descent.levelOne_fibre
#print axioms Paper60.Descent.fibre_1728
#print axioms Paper60.Descent.fibre_0
#print axioms Paper60.Descent.finite_locus
#print axioms Paper60.Descent.aut_ordinary
#print axioms Paper60.Descent.aut_1728
#print axioms Paper60.Descent.aut_0
#print axioms Paper60.Descent.pairIso_equivalence
#print axioms Paper60.Descent.pairs_classified
#print axioms Paper60.Descent.classify_ordinary
#print axioms Paper60.Descent.classify_1728
#print axioms Paper60.Descent.classify_0
#print axioms Paper60.Descent.coarse_fibre_equiv_isoClasses
#print axioms Paper60.Descent.galPair_iso
#print axioms Paper60.Descent.diamondPair_iso
#print axioms Paper60.Descent.psiOf_galois
#print axioms Paper60.Descent.fibres_equivariant
#print axioms Paper60.Descent.jBar_mem_twistedInvariants
#print axioms Paper60.Descent.isOver_galois
#print axioms Paper60.Descent.levelOne_galois
#print axioms Paper60.Descent.levelOne_isoClass_subsingleton
#print axioms Paper60.Descent.coarse_fibre_equiv_isoClasses_all
#print axioms Paper60.Descent.forgetPair_iso
#print axioms Paper60.Descent.fibres_forget
#print axioms Paper60.Descent.degree_eq_card_markings
#print axioms Paper60.Descent.degree_eq_index
