import PrimeFive

/-! # Axiom audit for the prime-5 certificates and the residual reduction -/

#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel36
#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel48
#print axioms Paper60.OggPort.Scan.Eisen.fiber_cusp
#print axioms Paper60.OggPort.Scan.Eisen.fiber_cusp_of_rows
#print axioms Paper60.OggPort.Scan.Eisen.fibers42
#print axioms Paper60.OggPort.Scan.Eisen.periods42
#print axioms Paper60.OggPort.Scan.Five.Level36.atInfinity
#print axioms Paper60.OggPort.Scan.Five.Level36.atZero
#print axioms Paper60.OggPort.Scan.Five.Level36.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level36.cuspidal
#print axioms Paper60.OggPort.Scan.Five.Level36.cycle
#print axioms Paper60.OggPort.Scan.Five.Level36.degree_bound
#print axioms Paper60.OggPort.Scan.Five.Level36.diamondChecked
#print axioms Paper60.OggPort.Scan.Five.Level36.expanded
#print axioms Paper60.OggPort.Scan.Five.Level36.generates
#print axioms Paper60.OggPort.Scan.Five.Level36.genus
#print axioms Paper60.OggPort.Scan.Five.Level36.grouped
#print axioms Paper60.OggPort.Scan.Five.Level36.heckeChecked
#print axioms Paper60.OggPort.Scan.Five.Level36.invariant
#print axioms Paper60.OggPort.Scan.Five.Level36.job
#print axioms Paper60.OggPort.Scan.Five.Level36.modular
#print axioms Paper60.OggPort.Scan.Five.Level36.pivots
#print axioms Paper60.OggPort.Scan.Five.Level36.rotates
#print axioms Paper60.OggPort.Scan.Five.Level36.rows
#print axioms Paper60.OggPort.Scan.Five.Level36.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level36.traceChecked
#print axioms Paper60.OggPort.Scan.Five.Level36.trace_eq
#print axioms Paper60.OggPort.Scan.Five.Level36.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level36.valid
#print axioms Paper60.OggPort.Scan.Five.Level36.weights
#print axioms Paper60.OggPort.Scan.Five.Level42.atInfinity
#print axioms Paper60.OggPort.Scan.Five.Level42.atZero
#print axioms Paper60.OggPort.Scan.Five.Level42.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level42.cuspidal
#print axioms Paper60.OggPort.Scan.Five.Level42.cycle
#print axioms Paper60.OggPort.Scan.Five.Level42.degree_bound
#print axioms Paper60.OggPort.Scan.Five.Level42.diamondChecked
#print axioms Paper60.OggPort.Scan.Five.Level42.expanded
#print axioms Paper60.OggPort.Scan.Five.Level42.generates
#print axioms Paper60.OggPort.Scan.Five.Level42.genus
#print axioms Paper60.OggPort.Scan.Five.Level42.grouped
#print axioms Paper60.OggPort.Scan.Five.Level42.heckeChecked
#print axioms Paper60.OggPort.Scan.Five.Level42.invariant
#print axioms Paper60.OggPort.Scan.Five.Level42.job
#print axioms Paper60.OggPort.Scan.Five.Level42.modular
#print axioms Paper60.OggPort.Scan.Five.Level42.pivots
#print axioms Paper60.OggPort.Scan.Five.Level42.rotates
#print axioms Paper60.OggPort.Scan.Five.Level42.rows
#print axioms Paper60.OggPort.Scan.Five.Level42.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level42.traceChecked
#print axioms Paper60.OggPort.Scan.Five.Level42.trace_eq
#print axioms Paper60.OggPort.Scan.Five.Level42.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level42.valid
#print axioms Paper60.OggPort.Scan.Five.Level42.weights
#print axioms Paper60.OggPort.Scan.Five.Level42H2.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level42H2.genus
#print axioms Paper60.OggPort.Scan.Five.Level42H2.job
#print axioms Paper60.OggPort.Scan.Five.Level42H2.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level42H2.trace_bound
#print axioms Paper60.OggPort.Scan.Five.Level42H2.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level42H2.valid
#print axioms Paper60.OggPort.Scan.Five.Level48A.atInfinity
#print axioms Paper60.OggPort.Scan.Five.Level48A.atZero
#print axioms Paper60.OggPort.Scan.Five.Level48A.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level48A.cuspidal
#print axioms Paper60.OggPort.Scan.Five.Level48A.cycle
#print axioms Paper60.OggPort.Scan.Five.Level48A.degree_bound
#print axioms Paper60.OggPort.Scan.Five.Level48A.diamondChecked
#print axioms Paper60.OggPort.Scan.Five.Level48A.expanded
#print axioms Paper60.OggPort.Scan.Five.Level48A.generates
#print axioms Paper60.OggPort.Scan.Five.Level48A.genus
#print axioms Paper60.OggPort.Scan.Five.Level48A.grouped
#print axioms Paper60.OggPort.Scan.Five.Level48A.heckeChecked
#print axioms Paper60.OggPort.Scan.Five.Level48A.invariant
#print axioms Paper60.OggPort.Scan.Five.Level48A.job
#print axioms Paper60.OggPort.Scan.Five.Level48A.modular
#print axioms Paper60.OggPort.Scan.Five.Level48A.pivots
#print axioms Paper60.OggPort.Scan.Five.Level48A.rotates
#print axioms Paper60.OggPort.Scan.Five.Level48A.rows
#print axioms Paper60.OggPort.Scan.Five.Level48A.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level48A.traceChecked
#print axioms Paper60.OggPort.Scan.Five.Level48A.trace_eq
#print axioms Paper60.OggPort.Scan.Five.Level48A.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level48A.valid
#print axioms Paper60.OggPort.Scan.Five.Level48A.weights
#print axioms Paper60.OggPort.Scan.Five.Level48B.atInfinity
#print axioms Paper60.OggPort.Scan.Five.Level48B.atZero
#print axioms Paper60.OggPort.Scan.Five.Level48B.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level48B.cuspidal
#print axioms Paper60.OggPort.Scan.Five.Level48B.cycle
#print axioms Paper60.OggPort.Scan.Five.Level48B.degree_bound
#print axioms Paper60.OggPort.Scan.Five.Level48B.diamondChecked
#print axioms Paper60.OggPort.Scan.Five.Level48B.expanded
#print axioms Paper60.OggPort.Scan.Five.Level48B.generates
#print axioms Paper60.OggPort.Scan.Five.Level48B.genus
#print axioms Paper60.OggPort.Scan.Five.Level48B.grouped
#print axioms Paper60.OggPort.Scan.Five.Level48B.heckeChecked
#print axioms Paper60.OggPort.Scan.Five.Level48B.invariant
#print axioms Paper60.OggPort.Scan.Five.Level48B.job
#print axioms Paper60.OggPort.Scan.Five.Level48B.modular
#print axioms Paper60.OggPort.Scan.Five.Level48B.pivots
#print axioms Paper60.OggPort.Scan.Five.Level48B.rotates
#print axioms Paper60.OggPort.Scan.Five.Level48B.rows
#print axioms Paper60.OggPort.Scan.Five.Level48B.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level48B.traceChecked
#print axioms Paper60.OggPort.Scan.Five.Level48B.trace_eq
#print axioms Paper60.OggPort.Scan.Five.Level48B.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level48B.valid
#print axioms Paper60.OggPort.Scan.Five.Level48B.weights
#print axioms Paper60.OggPort.Scan.Five.Level48H2.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level48H2.genus
#print axioms Paper60.OggPort.Scan.Five.Level48H2.job
#print axioms Paper60.OggPort.Scan.Five.Level48H2.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level48H2.trace_bound
#print axioms Paper60.OggPort.Scan.Five.Level48H2.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level48H2.valid
#print axioms Paper60.OggPort.Scan.Five.Level84H8.both_modular
#print axioms Paper60.OggPort.Scan.Five.Level84H8.genus
#print axioms Paper60.OggPort.Scan.Five.Level84H8.job
#print axioms Paper60.OggPort.Scan.Five.Level84H8.small_cm
#print axioms Paper60.OggPort.Scan.Five.Level84H8.trace_bound
#print axioms Paper60.OggPort.Scan.Five.Level84H8.trace_test
#print axioms Paper60.OggPort.Scan.Five.Level84H8.valid
#print axioms Paper60.OggPort.Scan.Five.digits
#print axioms Paper60.OggPort.Scan.Five.partition
#print axioms Paper60.OggPort.Scan.Five.reduce_residual
#print axioms Paper60.OggPort.Scan.Five.series_eq
#print axioms Paper60.OggPort.Scan.Five.solved

#print Paper60.OggPort.Scan.both
#check Paper60.OggPort.Scan.Five.Level36.both_modular
#check Paper60.OggPort.Scan.Five.Level36.trace_eq
#check Paper60.OggPort.Scan.Five.Level42.both_modular
#check Paper60.OggPort.Scan.Five.Level42.trace_eq
#check Paper60.OggPort.Scan.Five.Level42H2.both_modular
#check Paper60.OggPort.Scan.Five.Level42H2.trace_bound
#check Paper60.OggPort.Scan.Five.Level48A.both_modular
#check Paper60.OggPort.Scan.Five.Level48A.trace_eq
#check Paper60.OggPort.Scan.Five.Level48B.both_modular
#check Paper60.OggPort.Scan.Five.Level48B.trace_eq
#check Paper60.OggPort.Scan.Five.Level48H2.both_modular
#check Paper60.OggPort.Scan.Five.Level48H2.trace_bound
#check Paper60.OggPort.Scan.Five.Level84H8.both_modular
#check Paper60.OggPort.Scan.Five.Level84H8.trace_bound
#check Paper60.OggPort.Scan.Five.partition
#check Paper60.OggPort.Scan.Five.reduce_residual
#check Paper60.OggPort.Scan.Five.solved
