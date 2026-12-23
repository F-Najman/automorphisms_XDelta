import PrimeTwo

/-! # Axiom audit for the mixed Eisenstein proofs and the residual reduction -/

#print axioms Paper60.OggPort.Scan.Eisen.MixedCusp.constant_of_fiber
#print axioms Paper60.OggPort.Scan.Eisen.Paired.balanced_cusp
#print axioms Paper60.OggPort.Scan.Eisen.Paired.cusp_of_cancel
#print axioms Paper60.OggPort.Scan.Eisen.Paired.level33
#print axioms Paper60.OggPort.Scan.Eisen.Paired.level35
#print axioms Paper60.OggPort.Scan.Eisen.Paired.level39
#print axioms Paper60.OggPort.Scan.Eisen.Paired.level45
#print axioms Paper60.OggPort.Scan.Eisen.Paired.level57
#print axioms Paper60.OggPort.Scan.Eisen.Paired.quad_cusp
#print axioms Paper60.OggPort.Scan.Eisen.span_trace
#print axioms Paper60.OggPort.Scan.Mixed.Level33.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level33.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level33.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level33.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level33.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level33.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level33.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level33.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level33.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level33.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level33.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level33.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level33.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level33.job
#print axioms Paper60.OggPort.Scan.Mixed.Level33.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level33.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level33.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level33.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level33.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level33.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level33.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level33.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level33.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level33.trace_eq
#print axioms Paper60.OggPort.Scan.Mixed.Level33.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level33.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level33.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.job
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.trace_eq
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level35A.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.job
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.trace_eq
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level35B.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.job
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.trace_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level35H4.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.job
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.trace_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level35H6.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.job
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.trace_eq
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level39A.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.job
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.trace_eq
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level39B.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.job
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.trace_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level39H4.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.job
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.trace_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level39H6.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level45.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level45.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level45.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level45.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level45.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level45.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level45.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level45.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level45.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level45.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level45.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level45.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level45.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level45.job
#print axioms Paper60.OggPort.Scan.Mixed.Level45.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level45.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level45.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level45.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level45.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level45.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level45.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level45.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level45.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level45.trace_eq
#print axioms Paper60.OggPort.Scan.Mixed.Level45.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level45.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level45.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.involution
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.job
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.paired
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.pairedWeights
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.trace_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level57A.weights
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.aligned
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.atInfinity
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.atZero
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.balanced
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.both_modular
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.cuspidal
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.cycle
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.degree_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.diamondChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.expanded
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.generates
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.genus
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.heckeChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.invariant
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.job
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.modular
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.pivots
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.residual
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.rotates
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.rows
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.small_cm
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.traceChecked
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.trace_bound
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.trace_test
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.valid
#print axioms Paper60.OggPort.Scan.Mixed.Level57B.weights
#print axioms Paper60.OggPort.Scan.Mixed.cm35
#print axioms Paper60.OggPort.Scan.Mixed.cm_checked
#print axioms Paper60.OggPort.Scan.Mixed.modular_of_trace
#print axioms Paper60.OggPort.Scan.Mixed.reduce_residual
#print axioms Paper60.OggPort.Scan.Mixed.residual_two

#print Paper60.OggPort.Scan.both
#check Paper60.OggPort.Scan.Mixed.Level33.both_modular
#check Paper60.OggPort.Scan.Mixed.Level33.trace_eq
#check Paper60.OggPort.Scan.Mixed.Level35A.both_modular
#check Paper60.OggPort.Scan.Mixed.Level35A.trace_eq
#check Paper60.OggPort.Scan.Mixed.Level35B.both_modular
#check Paper60.OggPort.Scan.Mixed.Level35B.trace_eq
#check Paper60.OggPort.Scan.Mixed.Level35H4.both_modular
#check Paper60.OggPort.Scan.Mixed.Level35H4.trace_bound
#check Paper60.OggPort.Scan.Mixed.Level35H6.both_modular
#check Paper60.OggPort.Scan.Mixed.Level35H6.trace_bound
#check Paper60.OggPort.Scan.Mixed.Level39A.both_modular
#check Paper60.OggPort.Scan.Mixed.Level39A.trace_eq
#check Paper60.OggPort.Scan.Mixed.Level39B.both_modular
#check Paper60.OggPort.Scan.Mixed.Level39B.trace_eq
#check Paper60.OggPort.Scan.Mixed.Level39H4.both_modular
#check Paper60.OggPort.Scan.Mixed.Level39H4.trace_bound
#check Paper60.OggPort.Scan.Mixed.Level39H6.both_modular
#check Paper60.OggPort.Scan.Mixed.Level39H6.trace_bound
#check Paper60.OggPort.Scan.Mixed.Level45.both_modular
#check Paper60.OggPort.Scan.Mixed.Level45.trace_eq
#check Paper60.OggPort.Scan.Mixed.Level57A.both_modular
#check Paper60.OggPort.Scan.Mixed.Level57A.trace_bound
#check Paper60.OggPort.Scan.Mixed.Level57B.both_modular
#check Paper60.OggPort.Scan.Mixed.Level57B.trace_bound
#check Paper60.OggPort.Scan.Mixed.reduce_residual
#check Paper60.OggPort.Scan.Mixed.residual_two
