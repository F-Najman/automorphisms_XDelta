import ArithmeticDescent

/-! Public statements and transitive axiom dependencies. -/

#check Paper60.Arithmetic.twisted_tensor
#print axioms Paper60.Arithmetic.twisted_tensor
#check Paper60.Arithmetic.twisted_generator
#print axioms Paper60.Arithmetic.twisted_generator
#check Paper60.Arithmetic.twisted_curve
#print axioms Paper60.Arithmetic.twisted_curve
#check Paper60.Arithmetic.arithmeticJ_eq
#print axioms Paper60.Arithmetic.arithmeticJ_eq
#check Paper60.Arithmetic.arithmeticJ_fixed
#print axioms Paper60.Arithmetic.arithmeticJ_fixed
#check Paper60.Arithmetic.rationalJ
#print axioms Paper60.Arithmetic.rationalJ
#check Paper60.Arithmetic.base
#print axioms Paper60.Arithmetic.base
#check Paper60.Arithmetic.integral_base
#print axioms Paper60.Arithmetic.integral_base
#check Paper60.Arithmetic.RationalCurve
#print axioms Paper60.Arithmetic.RationalCurve
#check Paper60.Arithmetic.rationalCurve_nonempty
#print axioms Paper60.Arithmetic.rationalCurve_nonempty
#check Paper60.Arithmetic.move_nonunit
#print axioms Paper60.Arithmetic.move_nonunit
#check Paper60.Arithmetic.specAut
#print axioms Paper60.Arithmetic.specAut
#check Paper60.Arithmetic.specAut_base
#print axioms Paper60.Arithmetic.specAut_base
#check Paper60.Arithmetic.RationalCurve.projection
#print axioms Paper60.Arithmetic.RationalCurve.projection
#check Paper60.Arithmetic.RationalCurve.points
#print axioms Paper60.Arithmetic.RationalCurve.points
#check Paper60.Arithmetic.RationalCurve.points_galois
#print axioms Paper60.Arithmetic.RationalCurve.points_galois
#check Paper60.Arithmetic.RationalCurve.centre
#print axioms Paper60.Arithmetic.RationalCurve.centre
#check Paper60.Arithmetic.RationalCurve.centre_apply
#print axioms Paper60.Arithmetic.RationalCurve.centre_apply
#check Paper60.Arithmetic.RationalCurve.valuation_centre
#print axioms Paper60.Arithmetic.RationalCurve.valuation_centre
#check Paper60.Arithmetic.rationalJ_transcendental
#print axioms Paper60.Arithmetic.rationalJ_transcendental
#check Paper60.Arithmetic.jField
#print axioms Paper60.Arithmetic.jField
#check Paper60.Arithmetic.jField_X
#print axioms Paper60.Arithmetic.jField_X
#check Paper60.Arithmetic.jField_finite
#print axioms Paper60.Arithmetic.jField_finite
#check Paper60.Arithmetic.jField_integral
#print axioms Paper60.Arithmetic.jField_integral
#check Paper60.Arithmetic.line_nonempty
#print axioms Paper60.Arithmetic.line_nonempty
#check Paper60.Arithmetic.infinity
#print axioms Paper60.Arithmetic.infinity
#check Paper60.Arithmetic.at_infinity_iff
#print axioms Paper60.Arithmetic.at_infinity_iff
#check Paper60.Arithmetic.JMap
#print axioms Paper60.Arithmetic.JMap
#check Paper60.Arithmetic.jMap_nonempty
#print axioms Paper60.Arithmetic.jMap_nonempty
#check Paper60.Arithmetic.RationalCurve.OverInfinity
#print axioms Paper60.Arithmetic.RationalCurve.OverInfinity
#check Paper60.Arithmetic.RationalCurve.overInfinity_iff
#print axioms Paper60.Arithmetic.RationalCurve.overInfinity_iff
#check Paper60.Arithmetic.RationalCurve.overInfinity_galois
#print axioms Paper60.Arithmetic.RationalCurve.overInfinity_galois
#check Paper60.Arithmetic.RationalCurve.cusp_galois
#print axioms Paper60.Arithmetic.RationalCurve.cusp_galois
#check Paper60.Arithmetic.RationalCurve.cusps
#print axioms Paper60.Arithmetic.RationalCurve.cusps
#check Paper60.Arithmetic.RationalCurve.cusp_apply
#print axioms Paper60.Arithmetic.RationalCurve.cusp_apply
#check Paper60.Arithmetic.RationalCurve.HasJ
#print axioms Paper60.Arithmetic.RationalCurve.HasJ
#check Paper60.Arithmetic.RationalCurve.section_value
#print axioms Paper60.Arithmetic.RationalCurve.section_value
#check Paper60.Arithmetic.RationalCurve.hasJ_iff_residue
#print axioms Paper60.Arithmetic.RationalCurve.hasJ_iff_residue
#check Paper60.Arithmetic.RationalCurve.jBar_eq
#print axioms Paper60.Arithmetic.RationalCurve.jBar_eq
#check Paper60.Arithmetic.RationalCurve.j_ne_constant
#print axioms Paper60.Arithmetic.RationalCurve.j_ne_constant
#check Paper60.Arithmetic.RationalCurve.hasJ_iff_isOver
#print axioms Paper60.Arithmetic.RationalCurve.hasJ_iff_isOver
#check Paper60.Arithmetic.RationalCurve.finiteFibre
#print axioms Paper60.Arithmetic.RationalCurve.finiteFibre
#check Paper60.Arithmetic.RationalCurve.isOver_galois
#print axioms Paper60.Arithmetic.RationalCurve.isOver_galois
#check Paper60.Weighted.projectOrbit
#print axioms Paper60.Weighted.projectOrbit
#check Paper60.Weighted.projectOrbit_injective
#print axioms Paper60.Weighted.projectOrbit_injective
#check Paper60.Weighted.Branch
#print axioms Paper60.Weighted.Branch
#check Paper60.Weighted.card_branch
#print axioms Paper60.Weighted.card_branch
#check Paper60.Weighted.branch
#print axioms Paper60.Weighted.branch
#check Paper60.Weighted.branch_mk
#print axioms Paper60.Weighted.branch_mk
#check Paper60.Weighted.branch_eq_iff
#print axioms Paper60.Weighted.branch_eq_iff
#check Paper60.Weighted.branch_first
#print axioms Paper60.Weighted.branch_first
#check Paper60.Weighted.branch_surj
#print axioms Paper60.Weighted.branch_surj
#check Paper60.Weighted.multiplicity
#print axioms Paper60.Weighted.multiplicity
#check Paper60.Weighted.Lines
#print axioms Paper60.Weighted.Lines
#check Paper60.Weighted.card_span
#print axioms Paper60.Weighted.card_span
#check Paper60.Weighted.line_finite
#print axioms Paper60.Weighted.line_finite
#check Paper60.Weighted.line_annihilate
#print axioms Paper60.Weighted.line_annihilate
#check Paper60.Weighted.line_generated
#print axioms Paper60.Weighted.line_generated
#check Paper60.Weighted.Torsion
#print axioms Paper60.Weighted.Torsion
#check Paper60.Weighted.count_lines
#print axioms Paper60.Weighted.count_lines
#check Paper60.Weighted.latticePoint
#print axioms Paper60.Weighted.latticePoint
#check Paper60.Weighted.latticePoint_torsion
#print axioms Paper60.Weighted.latticePoint_torsion
#check Paper60.Weighted.latticePoint_congr
#print axioms Paper60.Weighted.latticePoint_congr
#check Paper60.Weighted.lines_bound
#print axioms Paper60.Weighted.lines_bound
#check Paper60.Weighted.sum_points_coeff
#print axioms Paper60.Weighted.sum_points_coeff
#check Paper60.Weighted.finite_branch
#print axioms Paper60.Weighted.finite_branch
#check Paper60.Weighted.first_sum
#print axioms Paper60.Weighted.first_sum
#check Paper60.Weighted.target
#print axioms Paper60.Weighted.target
#check Paper60.Weighted.target_mk
#print axioms Paper60.Weighted.target_mk
#check Paper60.Weighted.marked_sum
#print axioms Paper60.Weighted.marked_sum
#check Paper60.Weighted.generator
#print axioms Paper60.Weighted.generator
#check Paper60.Weighted.generator_eq
#print axioms Paper60.Weighted.generator_eq
#check Paper60.Weighted.generator_order
#print axioms Paper60.Weighted.generator_order
#check Paper60.Weighted.generator_mul
#print axioms Paper60.Weighted.generator_mul
#check Paper60.Weighted.generator_horizontal
#print axioms Paper60.Weighted.generator_horizontal
#check Paper60.Weighted.generator_mem
#print axioms Paper60.Weighted.generator_mem
#check Paper60.Weighted.generator_span_eq
#print axioms Paper60.Weighted.generator_span_eq
#check Paper60.Weighted.kernelLine
#print axioms Paper60.Weighted.kernelLine
#check Paper60.Weighted.kernelLine_mk
#print axioms Paper60.Weighted.kernelLine_mk
#check Paper60.Weighted.kernelLine_injective
#print axioms Paper60.Weighted.kernelLine_injective
#check Paper60.Weighted.kernelEquiv
#print axioms Paper60.Weighted.kernelEquiv
#check Paper60.Weighted.marks
#print axioms Paper60.Weighted.marks
#check Paper60.Weighted.torusPoint
#print axioms Paper60.Weighted.torusPoint
#check Paper60.Weighted.marks_change
#print axioms Paper60.Weighted.marks_change
#check Paper60.Weighted.TorusArrow
#print axioms Paper60.Weighted.TorusArrow
#check Paper60.Weighted.TorusArrow.quotient
#print axioms Paper60.Weighted.TorusArrow.quotient
#check Paper60.Weighted.diagonal_arrow
#print axioms Paper60.Weighted.diagonal_arrow
#check Paper60.Weighted.target_arrow
#print axioms Paper60.Weighted.target_arrow
#check Paper60.Weighted.quotientPoint
#print axioms Paper60.Weighted.quotientPoint
#check Paper60.Weighted.quotientPoint_spec
#print axioms Paper60.Weighted.quotientPoint_spec
#check Paper60.Weighted.torus_sum
#print axioms Paper60.Weighted.torus_sum
#check Paper60.Weighted.torus_coefficient
#print axioms Paper60.Weighted.torus_coefficient
#check Paper60.Weighted.pair
#print axioms Paper60.Weighted.pair
#check Paper60.Weighted.curve
#print axioms Paper60.Weighted.curve
#check Paper60.Weighted.EC
#print axioms Paper60.Weighted.EC
#check Paper60.Weighted.point
#print axioms Paper60.Weighted.point
#check Paper60.Weighted.curve_elliptic
#print axioms Paper60.Weighted.curve_elliptic
#check Paper60.Weighted.curve_j
#print axioms Paper60.Weighted.curve_j
#check Paper60.Weighted.pointMap
#print axioms Paper60.Weighted.pointMap
#check Paper60.Weighted.point_zero
#print axioms Paper60.Weighted.point_zero
#check Paper60.Weighted.point_ker
#print axioms Paper60.Weighted.point_ker
#check Paper60.Weighted.point_surj
#print axioms Paper60.Weighted.point_surj
#check Paper60.Weighted.uniformize
#print axioms Paper60.Weighted.uniformize
#check Paper60.Weighted.uniformize_mk
#print axioms Paper60.Weighted.uniformize_mk
#check Paper60.Weighted.point_order
#print axioms Paper60.Weighted.point_order
#check Paper60.Weighted.marking
#print axioms Paper60.Weighted.marking
#check Paper60.Weighted.uniformize_marks
#print axioms Paper60.Weighted.uniformize_marks
#check Paper60.Weighted.Rational
#print axioms Paper60.Weighted.Rational
#check Paper60.Weighted.rational_of_scalar
#print axioms Paper60.Weighted.rational_of_scalar
#check Paper60.Weighted.scalar_of_rational
#print axioms Paper60.Weighted.scalar_of_rational
#check Paper60.Weighted.mapLines
#print axioms Paper60.Weighted.mapLines
#check Paper60.Weighted.mem_mapLines
#print axioms Paper60.Weighted.mem_mapLines
#check Paper60.Weighted.Isogeny
#print axioms Paper60.Weighted.Isogeny
#check Paper60.Weighted.TorusArrow.toIsogeny
#print axioms Paper60.Weighted.TorusArrow.toIsogeny
#check Paper60.Weighted.Cyclic
#print axioms Paper60.Weighted.Cyclic
#check Paper60.Weighted.branchEquiv
#print axioms Paper60.Weighted.branchEquiv
#check Paper60.Weighted.firstPoint
#print axioms Paper60.Weighted.firstPoint
#check Paper60.Weighted.secondPoint
#print axioms Paper60.Weighted.secondPoint
#check Paper60.Weighted.secondPoint_spec
#print axioms Paper60.Weighted.secondPoint_spec
#check Paper60.Weighted.cyclic_card
#print axioms Paper60.Weighted.cyclic_card
#check Paper60.Weighted.cyclic_finite
#print axioms Paper60.Weighted.cyclic_finite
#check Paper60.Weighted.firstPoint_weight
#print axioms Paper60.Weighted.firstPoint_weight
#check Paper60.Weighted.weighted_sum
#print axioms Paper60.Weighted.weighted_sum
#check Paper60.Weighted.weighted_coefficient
#print axioms Paper60.Weighted.weighted_coefficient
#check Paper60.Weighted.affine_unique
#print axioms Paper60.Weighted.affine_unique
#check Paper60.Weighted.lattice_coords
#print axioms Paper60.Weighted.lattice_coords
#check Paper60.Weighted.lattice_matrix
#print axioms Paper60.Weighted.lattice_matrix
#check Paper60.Weighted.MarkedIso
#print axioms Paper60.Weighted.MarkedIso
#check Paper60.Weighted.scalar_ne
#print axioms Paper60.Weighted.scalar_ne
#check Paper60.Weighted.mark_generator_mem
#print axioms Paper60.Weighted.mark_generator_mem
#check Paper60.Weighted.MarkedIso.matrix
#print axioms Paper60.Weighted.MarkedIso.matrix
#check Paper60.Weighted.changeIso
#print axioms Paper60.Weighted.changeIso
#check Paper60.Weighted.eq_iff_markedIso
#print axioms Paper60.Weighted.eq_iff_markedIso
#check Paper60.Weighted.Isogeny.quotient
#print axioms Paper60.Weighted.Isogeny.quotient
#check Paper60.Weighted.Isogeny.quotient_mk
#print axioms Paper60.Weighted.Isogeny.quotient_mk
#check Paper60.Weighted.Isogeny.quotient_marking
#print axioms Paper60.Weighted.Isogeny.quotient_marking
#check Paper60.Weighted.Isogeny.compare
#print axioms Paper60.Weighted.Isogeny.compare
#check Paper60.Weighted.Isogeny.changeTarget
#print axioms Paper60.Weighted.Isogeny.changeTarget
#check Paper60.Weighted.secondPoint_iff
#print axioms Paper60.Weighted.secondPoint_iff
#check Paper60.Weighted.quotient_coefficient
#print axioms Paper60.Weighted.quotient_coefficient
#check Paper60.Weighted.hecke_of_quotients
#print axioms Paper60.Weighted.hecke_of_quotients
#check Paper60.Weighted.Aut
#print axioms Paper60.Weighted.Aut
#check Paper60.Weighted.aut_of_stabilizer
#print axioms Paper60.Weighted.aut_of_stabilizer
#check Paper60.Weighted.aut_matrix
#print axioms Paper60.Weighted.aut_matrix
#check Paper60.Weighted.branch_generator
#print axioms Paper60.Weighted.branch_generator
#check Paper60.Weighted.orbit_transport
#print axioms Paper60.Weighted.orbit_transport
#check Paper60.Weighted.firstPoint_iff
#print axioms Paper60.Weighted.firstPoint_iff
#check Paper60.Weighted.orbit_multiplicity
#print axioms Paper60.Weighted.orbit_multiplicity
#check Paper60.Weighted.scalar_unique
#print axioms Paper60.Weighted.scalar_unique
#check Paper60.Weighted.aut_card
#print axioms Paper60.Weighted.aut_card
#check Paper60.Weighted.aut_card_projective
#print axioms Paper60.Weighted.aut_card_projective
#check Paper60.Weighted.native
#print axioms Paper60.Weighted.native
#check Paper60.Weighted.native_analytic
#print axioms Paper60.Weighted.native_analytic
#check Paper60.Weighted.realize
#print axioms Paper60.Weighted.realize
#check Paper60.Weighted.realize_injective
#print axioms Paper60.Weighted.realize_injective
#check Paper60.Weighted.finite_iff
#print axioms Paper60.Weighted.finite_iff
#check Paper60.Weighted.onPoints
#print axioms Paper60.Weighted.onPoints
#check Paper60.Weighted.onPoints_analytic
#print axioms Paper60.Weighted.onPoints_analytic
#check Paper60.Weighted.onPoints_coeff
#print axioms Paper60.Weighted.onPoints_coeff
#check Paper60.Weighted.quotient_existsUnique
#print axioms Paper60.Weighted.quotient_existsUnique
#check Paper60.Weighted.onPoints_sum
#print axioms Paper60.Weighted.onPoints_sum
#check Paper60.Arithmetic.RationalCurve.ordinary
#print axioms Paper60.Arithmetic.RationalCurve.ordinary
#check Paper60.Arithmetic.RationalCurve.ordinary_spec
#print axioms Paper60.Arithmetic.RationalCurve.ordinary_spec
#check Paper60.Arithmetic.RationalCurve.ordinary_iff
#print axioms Paper60.Arithmetic.RationalCurve.ordinary_iff
#check Paper60.Arithmetic.RationalCurve.ordinary_galois
#print axioms Paper60.Arithmetic.RationalCurve.ordinary_galois
#check Paper60.Arithmetic.RationalCurve.ordinary_galois_point
#print axioms Paper60.Arithmetic.RationalCurve.ordinary_galois_point
#check Paper60.Arithmetic.RationalCurve.ordinary_diamond
#print axioms Paper60.Arithmetic.RationalCurve.ordinary_diamond
#check Paper60.Weber.Compatible
#print axioms Paper60.Weber.Compatible
#check Paper60.Weber.embed_integral
#print axioms Paper60.Weber.embed_integral
#check Paper60.Weber.embed_series
#print axioms Paper60.Weber.embed_series
#check Paper60.Weber.ratio
#print axioms Paper60.Weber.ratio
#check Paper60.Weber.weightTwo
#print axioms Paper60.Weber.weightTwo
#check Paper60.Weber.weightTwo_exp
#print axioms Paper60.Weber.weightTwo_exp
#check Paper60.Weber.e4_exp
#print axioms Paper60.Weber.e4_exp
#check Paper60.Weber.e6_exp
#print axioms Paper60.Weber.e6_exp
#check Paper60.Weber.e6_exp_ne
#print axioms Paper60.Weber.e6_exp_ne
#check Paper60.Weber.weber_ratio
#print axioms Paper60.Weber.weber_ratio
#check Paper60.Weber.c4
#print axioms Paper60.Weber.c4
#check Paper60.Weber.c6
#print axioms Paper60.Weber.c6
#check Paper60.Weber.e6_ne
#print axioms Paper60.Weber.e6_ne
#check Paper60.Weber.point_mul
#print axioms Paper60.Weber.point_mul
#check Paper60.Weber.point_mul_ne
#print axioms Paper60.Weber.point_mul_ne
#check Paper60.Weber.wv_point
#print axioms Paper60.Weber.wv_point
#check Paper60.Weber.weber_function
#print axioms Paper60.Weber.weber_function
#check Paper60.Weber.on_constant
#print axioms Paper60.Weber.on_constant
#check Paper60.Weber.on_residue
#print axioms Paper60.Weber.on_residue
#check Paper60.Weber.eval_residue
#print axioms Paper60.Weber.eval_residue
#check Paper60.Weber.on_value
#print axioms Paper60.Weber.on_value
#check Paper60.Weber.on_j
#print axioms Paper60.Weber.on_j
#check Paper60.Weber.roots
#print axioms Paper60.Weber.roots
#check Paper60.Weber.roots_map
#print axioms Paper60.Weber.roots_map
#check Paper60.Weber.ev
#print axioms Paper60.Weber.ev
#check Paper60.Weber.roots_eval
#print axioms Paper60.Weber.roots_eval
#check Paper60.Weber.bottom_le
#print axioms Paper60.Weber.bottom_le
#check Paper60.Weber.bottom_exp
#print axioms Paper60.Weber.bottom_exp
#check Paper60.Weber.coeff_pull
#print axioms Paper60.Weber.coeff_pull
#check Paper60.Weber.coeff_value
#print axioms Paper60.Weber.coeff_value
#check Paper60.Weber.marking_polynomial
#print axioms Paper60.Weber.marking_polynomial
#check Paper60.Weber.exists_compatible
#print axioms Paper60.Weber.exists_compatible
#check Paper60.Weber.Change
#print axioms Paper60.Weber.Change
#check Paper60.Weber.Change.nonempty
#print axioms Paper60.Weber.Change.nonempty
#check Paper60.Weber.Change.exists_of_j
#print axioms Paper60.Weber.Change.exists_of_j
#check Paper60.Weber.Change.preserves
#print axioms Paper60.Weber.Change.preserves
#check Paper60.Weber.Change.orbit
#print axioms Paper60.Weber.Change.orbit
#check Paper60.Weber.separate
#print axioms Paper60.Weber.separate
#check Paper60.Weber.fibre
#print axioms Paper60.Weber.fibre
#check Paper60.Weber.scalar
#print axioms Paper60.Weber.scalar
#check Paper60.Weber.Presentation
#print axioms Paper60.Weber.Presentation
#check Paper60.Weber.fibre_j
#print axioms Paper60.Weber.fibre_j
#check Paper60.Weber.presentation_of_poly
#print axioms Paper60.Weber.presentation_of_poly
#check Paper60.Weber.presentation_of_specializes
#print axioms Paper60.Weber.presentation_of_specializes
#check Paper60.Weber.ordinary_presentation
#print axioms Paper60.Weber.ordinary_presentation
#check Paper60.Weber.torsion_card
#print axioms Paper60.Weber.torsion_card
#check Paper60.Weber.torsion_finite
#print axioms Paper60.Weber.torsion_finite
#check Paper60.Weber.scalar_torsion
#print axioms Paper60.Weber.scalar_torsion
#check Paper60.Weber.Presentation.embed
#print axioms Paper60.Weber.Presentation.embed
#check Paper60.Weber.Presentation.injective
#print axioms Paper60.Weber.Presentation.injective
#check Paper60.Weber.Presentation.marking_image
#print axioms Paper60.Weber.Presentation.marking_image
#check Paper60.Weber.Presentation.torsion
#print axioms Paper60.Weber.Presentation.torsion
#check Paper60.Weber.Presentation.lines
#print axioms Paper60.Weber.Presentation.lines
#check Paper60.Weber.Presentation.lines_val
#print axioms Paper60.Weber.Presentation.lines_val
#check Paper60.Weber.Presentation.mem_lines
#print axioms Paper60.Weber.Presentation.mem_lines
#check Paper60.Weber.rational_extend
#print axioms Paper60.Weber.rational_extend
#check Paper60.Weber.finite_kernel
#print axioms Paper60.Weber.finite_kernel
#check Paper60.Weber.extend
#print axioms Paper60.Weber.extend
#check Paper60.Weber.descend
#print axioms Paper60.Weber.descend
#check Paper60.Weber.BarIsogeny
#print axioms Paper60.Weber.BarIsogeny
#check Paper60.Weber.Presentation.lift_map
#print axioms Paper60.Weber.Presentation.lift_map
#check Paper60.Weber.Presentation.descend_map
#print axioms Paper60.Weber.Presentation.descend_map
#check Paper60.Weber.Presentation.marks_iff
#print axioms Paper60.Weber.Presentation.marks_iff
#check Paper60.Weber.Presentation.kernel_down
#print axioms Paper60.Weber.Presentation.kernel_down
#check Paper60.Weber.Presentation.kernel_up
#print axioms Paper60.Weber.Presentation.kernel_up
#check Paper60.Weber.Presentation.nonzero_of_kernel
#print axioms Paper60.Weber.Presentation.nonzero_of_kernel
#check Paper60.Weber.Presentation.isogeny_iff
#print axioms Paper60.Weber.Presentation.isogeny_iff
#check Paper60.Weber.Represents
#print axioms Paper60.Weber.Represents
#check Paper60.Weber.isOver_of_point
#print axioms Paper60.Weber.isOver_of_point
#check Paper60.Weber.presentation_exists
#print axioms Paper60.Weber.presentation_exists
#check Paper60.Weber.model_at
#print axioms Paper60.Weber.model_at
#check Paper60.Weber.exists_model
#print axioms Paper60.Weber.exists_model
#check Paper60.Weber.represents_ordinary
#print axioms Paper60.Weber.represents_ordinary
#check Paper60.Weber.hecke_coeff
#print axioms Paper60.Weber.hecke_coeff
#check Paper60.Weber.hecke_sum
#print axioms Paper60.Weber.hecke_sum
#check Paper60.Weber.noncuspidal_hecke
#print axioms Paper60.Weber.noncuspidal_hecke
#check Paper60.Weber.ordinary_hecke
#print axioms Paper60.Weber.ordinary_hecke
#check Paper60.Weber.raw
#print axioms Paper60.Weber.raw
#check Paper60.Weber.corrected
#print axioms Paper60.Weber.corrected
#check Paper60.Weber.corrected_fixed
#print axioms Paper60.Weber.corrected_fixed
#check Paper60.Weber.raw_exp
#print axioms Paper60.Weber.raw_exp
#check Paper60.Weber.e4_exp_ne
#print axioms Paper60.Weber.e4_exp_ne
#check Paper60.Weber.correction
#print axioms Paper60.Weber.correction
#check Paper60.Weber.firstForm
#print axioms Paper60.Weber.firstForm
#check Paper60.Weber.first_exp
#print axioms Paper60.Weber.first_exp
#check Paper60.Weber.corrected_exp
#print axioms Paper60.Weber.corrected_exp
#check Paper60.Weber.square_exp
#print axioms Paper60.Weber.square_exp
#check Paper60.Weber.cube_exp
#print axioms Paper60.Weber.cube_exp
#check Paper60.Weber.den
#print axioms Paper60.Weber.den
#check Paper60.Weber.powerVal
#print axioms Paper60.Weber.powerVal
#check Paper60.Weber.den_map
#print axioms Paper60.Weber.den_map
#check Paper60.Weber.power_map
#print axioms Paper60.Weber.power_map
#check Paper60.Weber.den_change
#print axioms Paper60.Weber.den_change
#check Paper60.Weber.power_change
#print axioms Paper60.Weber.power_change
#check Paper60.Weber.first_square
#print axioms Paper60.Weber.first_square
#check Paper60.Weber.first_cube
#print axioms Paper60.Weber.first_cube
#check Paper60.Weber.square_value
#print axioms Paper60.Weber.square_value
#check Paper60.Weber.cube_value
#print axioms Paper60.Weber.cube_value
#check Paper60.Weber.power_value
#print axioms Paper60.Weber.power_value
#check Paper60.Weber.power_eval
#print axioms Paper60.Weber.power_eval
#check Paper60.Weber.power_eval_galois
#print axioms Paper60.Weber.power_eval_galois
#check Paper60.Weber.change_realize
#print axioms Paper60.Weber.change_realize
#check Paper60.Weber.representative
#print axioms Paper60.Weber.representative
#check Paper60.Weber.xOf
#print axioms Paper60.Weber.xOf
#check Paper60.Weber.x_formula
#print axioms Paper60.Weber.x_formula
#check Paper60.Weber.x_eq
#print axioms Paper60.Weber.x_eq
#check Paper60.Weber.den_or
#print axioms Paper60.Weber.den_or
#check Paper60.Weber.short_power
#print axioms Paper60.Weber.short_power
#check Paper60.Weber.scale_exists
#print axioms Paper60.Weber.scale_exists
#check Paper60.Weber.scale_fix
#print axioms Paper60.Weber.scale_fix
#check Paper60.Weber.point_exists
#print axioms Paper60.Weber.point_exists
#check Paper60.Weber.match_power
#print axioms Paper60.Weber.match_power
#check Paper60.Weber.presentation_of_powers
#print axioms Paper60.Weber.presentation_of_powers
#check Paper60.Weber.conjugate
#print axioms Paper60.Weber.conjugate
#check Paper60.Weber.change_j
#print axioms Paper60.Weber.change_j
#check Paper60.Weber.point_isOver
#print axioms Paper60.Weber.point_isOver
#check Paper60.Weber.full_galois
#print axioms Paper60.Weber.full_galois
#check Paper60.Weber.incl_meromorphic
#print axioms Paper60.Weber.incl_meromorphic
#check Paper60.Weber.over_iff
#print axioms Paper60.Weber.over_iff
#check Paper60.Weber.incl_diamond
#print axioms Paper60.Weber.incl_diamond
#check Paper60.Weber.incl_twist
#print axioms Paper60.Weber.incl_twist
#check Paper60.Weber.forget_galois
#print axioms Paper60.Weber.forget_galois
#check Paper60.Weber.interior_of_over
#print axioms Paper60.Weber.interior_of_over
#check Paper60.Weber.level_one
#print axioms Paper60.Weber.level_one
#check Paper60.Weber.transport
#print axioms Paper60.Weber.transport
#check Paper60.Weber.represents_galois
#print axioms Paper60.Weber.represents_galois
#check Paper60.Weber.primitive_coords
#print axioms Paper60.Weber.primitive_coords
#check Paper60.Weber.realize_row
#print axioms Paper60.Weber.realize_row
#check Paper60.Weber.primitive_row
#print axioms Paper60.Weber.primitive_row
#check Paper60.Weber.factor
#print axioms Paper60.Weber.factor
#check Paper60.Weber.factor_ne
#print axioms Paper60.Weber.factor_ne
#check Paper60.Weber.sl_form
#print axioms Paper60.Weber.sl_form
#check Paper60.Weber.den_sl
#print axioms Paper60.Weber.den_sl
#check Paper60.Weber.x_point
#print axioms Paper60.Weber.x_point
#check Paper60.Weber.x_sl
#print axioms Paper60.Weber.x_sl
#check Paper60.Weber.power_sl
#print axioms Paper60.Weber.power_sl
#check Paper60.Weber.uniformizes
#print axioms Paper60.Weber.uniformizes
#check Paper60.Weber.represents_surjective
#print axioms Paper60.Weber.represents_surjective
#check Paper60.Weber.BarIso
#print axioms Paper60.Weber.BarIso
#check Paper60.Weber.inverse_rational
#print axioms Paper60.Weber.inverse_rational
#check Paper60.Weber.Presentation.descend_iso_exact
#print axioms Paper60.Weber.Presentation.descend_iso_exact
#check Paper60.Weber.Presentation.extend_iso_exact
#print axioms Paper60.Weber.Presentation.extend_iso_exact
#check Paper60.Weber.eq_iff_iso
#print axioms Paper60.Weber.eq_iff_iso
#check Paper60.Weber.represents_unique
#print axioms Paper60.Weber.represents_unique
#check Paper60.Weber.Pair
#print axioms Paper60.Weber.Pair
#check Paper60.Weber.Pair.galois
#print axioms Paper60.Weber.Pair.galois
#check Paper60.Weber.pairSetoid
#print axioms Paper60.Weber.pairSetoid
#check Paper60.Weber.Classes
#print axioms Paper60.Weber.Classes
#check Paper60.Weber.Pair.cls
#print axioms Paper60.Weber.Pair.cls
#check Paper60.Weber.cls_eq
#print axioms Paper60.Weber.cls_eq
#check Paper60.Weber.pairPoint
#print axioms Paper60.Weber.pairPoint
#check Paper60.Weber.pairPoint_spec
#print axioms Paper60.Weber.pairPoint_spec
#check Paper60.Weber.pairPoint_eq
#print axioms Paper60.Weber.pairPoint_eq
#check Paper60.Weber.pairPoint_j
#print axioms Paper60.Weber.pairPoint_j
#check Paper60.Weber.pairPoint_finite
#print axioms Paper60.Weber.pairPoint_finite
#check Paper60.Weber.moduli
#print axioms Paper60.Weber.moduli
#check Paper60.Weber.moduli_apply
#print axioms Paper60.Weber.moduli_apply
#check Paper60.Weber.moduli_galois
#print axioms Paper60.Weber.moduli_galois
#check Paper60.Weber.relabel
#print axioms Paper60.Weber.relabel
#check Paper60.Weber.Pair.diamond
#print axioms Paper60.Weber.Pair.diamond
#check Paper60.Weber.label_exists
#print axioms Paper60.Weber.label_exists
#check Paper60.Weber.normalized_label
#print axioms Paper60.Weber.normalized_label
#check Paper60.Weber.presentation_diamond
#print axioms Paper60.Weber.presentation_diamond
#check Paper60.Weber.move
#print axioms Paper60.Weber.move
#check Paper60.Weber.represents_diamond
#print axioms Paper60.Weber.represents_diamond
#check Paper60.Weber.moduli_diamond
#print axioms Paper60.Weber.moduli_diamond
#check Paper60.Weber.Pair.Kernels
#print axioms Paper60.Weber.Pair.Kernels
#check Paper60.Weber.QuotientPair
#print axioms Paper60.Weber.QuotientPair
#check Paper60.Weber.moduli_coeff
#print axioms Paper60.Weber.moduli_coeff
#check Paper60.Weber.moduli_hecke
#print axioms Paper60.Weber.moduli_hecke
#check Paper60.Weber.quotient_unique
#print axioms Paper60.Weber.quotient_unique
#check Paper60.Weber.Presentation.faithful
#print axioms Paper60.Weber.Presentation.faithful
#check Paper60.Weber.Presentation.aut_card
#print axioms Paper60.Weber.Presentation.aut_card
#check Paper60.Weber.Presentation.maps_iff
#print axioms Paper60.Weber.Presentation.maps_iff
#check Paper60.Weber.Presentation.orbits
#print axioms Paper60.Weber.Presentation.orbits
#check Paper60.Weber.Presentation.local_weight
#print axioms Paper60.Weber.Presentation.local_weight
#check Paper60.Weighted.native_diamond
#print axioms Paper60.Weighted.native_diamond
#check Paper60.Weighted.native_galois
#print axioms Paper60.Weighted.native_galois
#check Paper60.Weighted.act
#print axioms Paper60.Weighted.act
#check Paper60.Weighted.onPoints_galois
#print axioms Paper60.Weighted.onPoints_galois
#check Paper60.Weighted.native_cusp
#print axioms Paper60.Weighted.native_cusp
#check Paper60.Weighted.onPoints_cusp
#print axioms Paper60.Weighted.onPoints_cusp
#check Paper60.Weber.represents_independent
#print axioms Paper60.Weber.represents_independent
#check Paper60.Weber.moduli_independent
#print axioms Paper60.Weber.moduli_independent
#check Paper60.Weber.stabilizer_bound
#print axioms Paper60.Weber.stabilizer_bound
#check Paper60.Weber.projective_order
#print axioms Paper60.Weber.projective_order
#check Paper60.Weber.fix_special
#print axioms Paper60.Weber.fix_special
#check Paper60.Weber.lift_to_delta
#print axioms Paper60.Weber.lift_to_delta
#check Paper60.Weber.lift_special
#print axioms Paper60.Weber.lift_special
#check Paper60.Weber.branch_index
#print axioms Paper60.Weber.branch_index
#check Paper60.Weber.regular_branch
#print axioms Paper60.Weber.regular_branch
#check Paper60.Weber.max_ramification
#print axioms Paper60.Weber.max_ramification
#check Paper60.Weber.Pair.order
#print axioms Paper60.Weber.Pair.order
#check Paper60.Weber.order_eq
#print axioms Paper60.Weber.order_eq
#check Paper60.Weber.ramification_at_pair
#print axioms Paper60.Weber.ramification_at_pair
#check Paper60.Weber.kernelSetoid
#print axioms Paper60.Weber.kernelSetoid
#check Paper60.Weber.Triples
#print axioms Paper60.Weber.Triples
#check Paper60.Weber.tripleClass
#print axioms Paper60.Weber.tripleClass
#check Paper60.Weber.triple_eq
#print axioms Paper60.Weber.triple_eq
#check Paper60.Weber.triple_iff
#print axioms Paper60.Weber.triple_iff
#check Paper60.Weber.triples
#print axioms Paper60.Weber.triples
#check Paper60.Weber.triple_weight
#print axioms Paper60.Weber.triple_weight
#check Paper60.Weber.triple_second
#print axioms Paper60.Weber.triple_second
#check Paper60.Weber.moduli_ramification
#print axioms Paper60.Weber.moduli_ramification
#check Paper60.Weber.cyclotomicEmbedding
#print axioms Paper60.Weber.cyclotomicEmbedding
#check Paper60.Weber.arithmetic_descent
#print axioms Paper60.Weber.arithmetic_descent
