import PrimeThree

/-! # Axiom audit for the prime-3 certificates and the residual reduction -/

#print axioms Paper60.OggPort.Scan.Eisen.Paired.three26
#print axioms Paper60.OggPort.Scan.Eisen.Paired.three32
#print axioms Paper60.OggPort.Scan.Eisen.Paired.three34
#print axioms Paper60.OggPort.Scan.Eisen.Paired.three38
#print axioms Paper60.OggPort.Scan.Eisen.Paired.three40
#print axioms Paper60.OggPort.Scan.Eisen.Paired.three50
#print axioms Paper60.OggPort.Scan.Eisen.Paired.three64
#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel100
#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel28
#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel40
#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel44
#print axioms Paper60.OggPort.Scan.Eisen.fiberLevel56
#print axioms Paper60.OggPort.Scan.Eisen.fiber_cusp
#print axioms Paper60.OggPort.Scan.Eisen.invariant_perms
#print axioms Paper60.OggPort.Scan.Eisen.span_at_prime
#print axioms Paper60.OggPort.Scan.Three.Circular.verify
#print axioms Paper60.OggPort.Scan.Three.Level100.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level100.atZero
#print axioms Paper60.OggPort.Scan.Three.Level100.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level100.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level100.cycle
#print axioms Paper60.OggPort.Scan.Three.Level100.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level100.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level100.expanded
#print axioms Paper60.OggPort.Scan.Three.Level100.generates
#print axioms Paper60.OggPort.Scan.Three.Level100.genus
#print axioms Paper60.OggPort.Scan.Three.Level100.grouped
#print axioms Paper60.OggPort.Scan.Three.Level100.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level100.invariant
#print axioms Paper60.OggPort.Scan.Three.Level100.job
#print axioms Paper60.OggPort.Scan.Three.Level100.modular
#print axioms Paper60.OggPort.Scan.Three.Level100.pivots
#print axioms Paper60.OggPort.Scan.Three.Level100.residual
#print axioms Paper60.OggPort.Scan.Three.Level100.rotates
#print axioms Paper60.OggPort.Scan.Three.Level100.rows
#print axioms Paper60.OggPort.Scan.Three.Level100.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level100.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level100.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level100.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level100.valid
#print axioms Paper60.OggPort.Scan.Three.Level100.weights
#print axioms Paper60.OggPort.Scan.Three.Level26.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level26.atZero
#print axioms Paper60.OggPort.Scan.Three.Level26.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level26.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level26.cycle
#print axioms Paper60.OggPort.Scan.Three.Level26.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level26.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level26.expanded
#print axioms Paper60.OggPort.Scan.Three.Level26.generates
#print axioms Paper60.OggPort.Scan.Three.Level26.genus
#print axioms Paper60.OggPort.Scan.Three.Level26.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level26.invariant
#print axioms Paper60.OggPort.Scan.Three.Level26.job
#print axioms Paper60.OggPort.Scan.Three.Level26.modular
#print axioms Paper60.OggPort.Scan.Three.Level26.pivots
#print axioms Paper60.OggPort.Scan.Three.Level26.residual
#print axioms Paper60.OggPort.Scan.Three.Level26.rotates
#print axioms Paper60.OggPort.Scan.Three.Level26.rows
#print axioms Paper60.OggPort.Scan.Three.Level26.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level26.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level26.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level26.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level26.valid
#print axioms Paper60.OggPort.Scan.Three.Level26.weights
#print axioms Paper60.OggPort.Scan.Three.Level28.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level28.atZero
#print axioms Paper60.OggPort.Scan.Three.Level28.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level28.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level28.cycle
#print axioms Paper60.OggPort.Scan.Three.Level28.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level28.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level28.expanded
#print axioms Paper60.OggPort.Scan.Three.Level28.generates
#print axioms Paper60.OggPort.Scan.Three.Level28.genus
#print axioms Paper60.OggPort.Scan.Three.Level28.grouped
#print axioms Paper60.OggPort.Scan.Three.Level28.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level28.invariant
#print axioms Paper60.OggPort.Scan.Three.Level28.job
#print axioms Paper60.OggPort.Scan.Three.Level28.modular
#print axioms Paper60.OggPort.Scan.Three.Level28.pivots
#print axioms Paper60.OggPort.Scan.Three.Level28.residual
#print axioms Paper60.OggPort.Scan.Three.Level28.rotates
#print axioms Paper60.OggPort.Scan.Three.Level28.rows
#print axioms Paper60.OggPort.Scan.Three.Level28.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level28.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level28.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level28.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level28.valid
#print axioms Paper60.OggPort.Scan.Three.Level28.weights
#print axioms Paper60.OggPort.Scan.Three.Level32.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level32.atZero
#print axioms Paper60.OggPort.Scan.Three.Level32.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level32.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level32.cycle
#print axioms Paper60.OggPort.Scan.Three.Level32.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level32.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level32.expanded
#print axioms Paper60.OggPort.Scan.Three.Level32.generates
#print axioms Paper60.OggPort.Scan.Three.Level32.genus
#print axioms Paper60.OggPort.Scan.Three.Level32.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level32.invariant
#print axioms Paper60.OggPort.Scan.Three.Level32.job
#print axioms Paper60.OggPort.Scan.Three.Level32.modular
#print axioms Paper60.OggPort.Scan.Three.Level32.pivots
#print axioms Paper60.OggPort.Scan.Three.Level32.residual
#print axioms Paper60.OggPort.Scan.Three.Level32.rotates
#print axioms Paper60.OggPort.Scan.Three.Level32.rows
#print axioms Paper60.OggPort.Scan.Three.Level32.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level32.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level32.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level32.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level32.valid
#print axioms Paper60.OggPort.Scan.Three.Level32.weights
#print axioms Paper60.OggPort.Scan.Three.Level34.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level34.atZero
#print axioms Paper60.OggPort.Scan.Three.Level34.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level34.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level34.cycle
#print axioms Paper60.OggPort.Scan.Three.Level34.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level34.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level34.expanded
#print axioms Paper60.OggPort.Scan.Three.Level34.generates
#print axioms Paper60.OggPort.Scan.Three.Level34.genus
#print axioms Paper60.OggPort.Scan.Three.Level34.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level34.invariant
#print axioms Paper60.OggPort.Scan.Three.Level34.job
#print axioms Paper60.OggPort.Scan.Three.Level34.modular
#print axioms Paper60.OggPort.Scan.Three.Level34.pivots
#print axioms Paper60.OggPort.Scan.Three.Level34.residual
#print axioms Paper60.OggPort.Scan.Three.Level34.rotates
#print axioms Paper60.OggPort.Scan.Three.Level34.rows
#print axioms Paper60.OggPort.Scan.Three.Level34.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level34.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level34.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level34.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level34.valid
#print axioms Paper60.OggPort.Scan.Three.Level34.weights
#print axioms Paper60.OggPort.Scan.Three.Level34H2.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level34H2.genus
#print axioms Paper60.OggPort.Scan.Three.Level34H2.job
#print axioms Paper60.OggPort.Scan.Three.Level34H2.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level34H2.trace_bound
#print axioms Paper60.OggPort.Scan.Three.Level34H2.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level34H2.valid
#print axioms Paper60.OggPort.Scan.Three.Level34H4.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level34H4.genus
#print axioms Paper60.OggPort.Scan.Three.Level34H4.job
#print axioms Paper60.OggPort.Scan.Three.Level34H4.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level34H4.trace_bound
#print axioms Paper60.OggPort.Scan.Three.Level34H4.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level34H4.valid
#print axioms Paper60.OggPort.Scan.Three.Level38.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level38.atZero
#print axioms Paper60.OggPort.Scan.Three.Level38.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level38.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level38.cycle
#print axioms Paper60.OggPort.Scan.Three.Level38.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level38.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level38.expanded
#print axioms Paper60.OggPort.Scan.Three.Level38.generates
#print axioms Paper60.OggPort.Scan.Three.Level38.genus
#print axioms Paper60.OggPort.Scan.Three.Level38.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level38.invariant
#print axioms Paper60.OggPort.Scan.Three.Level38.job
#print axioms Paper60.OggPort.Scan.Three.Level38.modular
#print axioms Paper60.OggPort.Scan.Three.Level38.pivots
#print axioms Paper60.OggPort.Scan.Three.Level38.residual
#print axioms Paper60.OggPort.Scan.Three.Level38.rotates
#print axioms Paper60.OggPort.Scan.Three.Level38.rows
#print axioms Paper60.OggPort.Scan.Three.Level38.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level38.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level38.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level38.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level38.valid
#print axioms Paper60.OggPort.Scan.Three.Level38.weights
#print axioms Paper60.OggPort.Scan.Three.Level40A.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level40A.atZero
#print axioms Paper60.OggPort.Scan.Three.Level40A.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level40A.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level40A.cycle
#print axioms Paper60.OggPort.Scan.Three.Level40A.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level40A.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level40A.expanded
#print axioms Paper60.OggPort.Scan.Three.Level40A.generates
#print axioms Paper60.OggPort.Scan.Three.Level40A.genus
#print axioms Paper60.OggPort.Scan.Three.Level40A.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level40A.invariant
#print axioms Paper60.OggPort.Scan.Three.Level40A.job
#print axioms Paper60.OggPort.Scan.Three.Level40A.modular
#print axioms Paper60.OggPort.Scan.Three.Level40A.pivots
#print axioms Paper60.OggPort.Scan.Three.Level40A.residual
#print axioms Paper60.OggPort.Scan.Three.Level40A.rotates
#print axioms Paper60.OggPort.Scan.Three.Level40A.rows
#print axioms Paper60.OggPort.Scan.Three.Level40A.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level40A.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level40A.trace_bound
#print axioms Paper60.OggPort.Scan.Three.Level40A.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level40A.valid
#print axioms Paper60.OggPort.Scan.Three.Level40A.weights
#print axioms Paper60.OggPort.Scan.Three.Level40B.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level40B.atZero
#print axioms Paper60.OggPort.Scan.Three.Level40B.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level40B.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level40B.cycle
#print axioms Paper60.OggPort.Scan.Three.Level40B.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level40B.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level40B.expanded
#print axioms Paper60.OggPort.Scan.Three.Level40B.generates
#print axioms Paper60.OggPort.Scan.Three.Level40B.genus
#print axioms Paper60.OggPort.Scan.Three.Level40B.grouped
#print axioms Paper60.OggPort.Scan.Three.Level40B.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level40B.invariant
#print axioms Paper60.OggPort.Scan.Three.Level40B.job
#print axioms Paper60.OggPort.Scan.Three.Level40B.modular
#print axioms Paper60.OggPort.Scan.Three.Level40B.pivots
#print axioms Paper60.OggPort.Scan.Three.Level40B.residual
#print axioms Paper60.OggPort.Scan.Three.Level40B.rotates
#print axioms Paper60.OggPort.Scan.Three.Level40B.rows
#print axioms Paper60.OggPort.Scan.Three.Level40B.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level40B.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level40B.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level40B.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level40B.valid
#print axioms Paper60.OggPort.Scan.Three.Level40B.weights
#print axioms Paper60.OggPort.Scan.Three.Level40H4.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level40H4.genus
#print axioms Paper60.OggPort.Scan.Three.Level40H4.job
#print axioms Paper60.OggPort.Scan.Three.Level40H4.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level40H4.trace_bound
#print axioms Paper60.OggPort.Scan.Three.Level40H4.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level40H4.valid
#print axioms Paper60.OggPort.Scan.Three.Level44.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level44.atZero
#print axioms Paper60.OggPort.Scan.Three.Level44.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level44.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level44.cycle
#print axioms Paper60.OggPort.Scan.Three.Level44.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level44.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level44.expanded
#print axioms Paper60.OggPort.Scan.Three.Level44.generates
#print axioms Paper60.OggPort.Scan.Three.Level44.genus
#print axioms Paper60.OggPort.Scan.Three.Level44.grouped
#print axioms Paper60.OggPort.Scan.Three.Level44.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level44.invariant
#print axioms Paper60.OggPort.Scan.Three.Level44.job
#print axioms Paper60.OggPort.Scan.Three.Level44.modular
#print axioms Paper60.OggPort.Scan.Three.Level44.pivots
#print axioms Paper60.OggPort.Scan.Three.Level44.residual
#print axioms Paper60.OggPort.Scan.Three.Level44.rotates
#print axioms Paper60.OggPort.Scan.Three.Level44.rows
#print axioms Paper60.OggPort.Scan.Three.Level44.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level44.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level44.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level44.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level44.valid
#print axioms Paper60.OggPort.Scan.Three.Level44.weights
#print axioms Paper60.OggPort.Scan.Three.Level50.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level50.atZero
#print axioms Paper60.OggPort.Scan.Three.Level50.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level50.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level50.cycle
#print axioms Paper60.OggPort.Scan.Three.Level50.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level50.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level50.expanded
#print axioms Paper60.OggPort.Scan.Three.Level50.generates
#print axioms Paper60.OggPort.Scan.Three.Level50.genus
#print axioms Paper60.OggPort.Scan.Three.Level50.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level50.invariant
#print axioms Paper60.OggPort.Scan.Three.Level50.job
#print axioms Paper60.OggPort.Scan.Three.Level50.modular
#print axioms Paper60.OggPort.Scan.Three.Level50.pivots
#print axioms Paper60.OggPort.Scan.Three.Level50.residual
#print axioms Paper60.OggPort.Scan.Three.Level50.rotates
#print axioms Paper60.OggPort.Scan.Three.Level50.rows
#print axioms Paper60.OggPort.Scan.Three.Level50.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level50.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level50.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level50.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level50.valid
#print axioms Paper60.OggPort.Scan.Three.Level50.weights
#print axioms Paper60.OggPort.Scan.Three.Level56A.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level56A.atZero
#print axioms Paper60.OggPort.Scan.Three.Level56A.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level56A.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level56A.cycle
#print axioms Paper60.OggPort.Scan.Three.Level56A.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level56A.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level56A.expanded
#print axioms Paper60.OggPort.Scan.Three.Level56A.generates
#print axioms Paper60.OggPort.Scan.Three.Level56A.genus
#print axioms Paper60.OggPort.Scan.Three.Level56A.grouped
#print axioms Paper60.OggPort.Scan.Three.Level56A.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level56A.invariant
#print axioms Paper60.OggPort.Scan.Three.Level56A.job
#print axioms Paper60.OggPort.Scan.Three.Level56A.modular
#print axioms Paper60.OggPort.Scan.Three.Level56A.pivots
#print axioms Paper60.OggPort.Scan.Three.Level56A.residual
#print axioms Paper60.OggPort.Scan.Three.Level56A.rotates
#print axioms Paper60.OggPort.Scan.Three.Level56A.rows
#print axioms Paper60.OggPort.Scan.Three.Level56A.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level56A.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level56A.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level56A.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level56A.valid
#print axioms Paper60.OggPort.Scan.Three.Level56A.weights
#print axioms Paper60.OggPort.Scan.Three.Level56B.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level56B.atZero
#print axioms Paper60.OggPort.Scan.Three.Level56B.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level56B.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level56B.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level56B.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level56B.expanded
#print axioms Paper60.OggPort.Scan.Three.Level56B.genus
#print axioms Paper60.OggPort.Scan.Three.Level56B.grouped
#print axioms Paper60.OggPort.Scan.Three.Level56B.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level56B.invariant
#print axioms Paper60.OggPort.Scan.Three.Level56B.job
#print axioms Paper60.OggPort.Scan.Three.Level56B.modular
#print axioms Paper60.OggPort.Scan.Three.Level56B.pivots
#print axioms Paper60.OggPort.Scan.Three.Level56B.residual
#print axioms Paper60.OggPort.Scan.Three.Level56B.rotates
#print axioms Paper60.OggPort.Scan.Three.Level56B.rows
#print axioms Paper60.OggPort.Scan.Three.Level56B.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level56B.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level56B.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level56B.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level56B.valid
#print axioms Paper60.OggPort.Scan.Three.Level56B.weights
#print axioms Paper60.OggPort.Scan.Three.Level56H6.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level56H6.genus
#print axioms Paper60.OggPort.Scan.Three.Level56H6.job
#print axioms Paper60.OggPort.Scan.Three.Level56H6.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level56H6.trace_bound
#print axioms Paper60.OggPort.Scan.Three.Level56H6.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level56H6.valid
#print axioms Paper60.OggPort.Scan.Three.Level64.atInfinity
#print axioms Paper60.OggPort.Scan.Three.Level64.atZero
#print axioms Paper60.OggPort.Scan.Three.Level64.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level64.cuspidal
#print axioms Paper60.OggPort.Scan.Three.Level64.cycle
#print axioms Paper60.OggPort.Scan.Three.Level64.degree_bound
#print axioms Paper60.OggPort.Scan.Three.Level64.diamondChecked
#print axioms Paper60.OggPort.Scan.Three.Level64.expanded
#print axioms Paper60.OggPort.Scan.Three.Level64.generates
#print axioms Paper60.OggPort.Scan.Three.Level64.genus
#print axioms Paper60.OggPort.Scan.Three.Level64.heckeChecked
#print axioms Paper60.OggPort.Scan.Three.Level64.invariant
#print axioms Paper60.OggPort.Scan.Three.Level64.job
#print axioms Paper60.OggPort.Scan.Three.Level64.modular
#print axioms Paper60.OggPort.Scan.Three.Level64.pivots
#print axioms Paper60.OggPort.Scan.Three.Level64.residual
#print axioms Paper60.OggPort.Scan.Three.Level64.rotates
#print axioms Paper60.OggPort.Scan.Three.Level64.rows
#print axioms Paper60.OggPort.Scan.Three.Level64.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level64.traceChecked
#print axioms Paper60.OggPort.Scan.Three.Level64.trace_eq
#print axioms Paper60.OggPort.Scan.Three.Level64.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level64.valid
#print axioms Paper60.OggPort.Scan.Three.Level64.weights
#print axioms Paper60.OggPort.Scan.Three.Level80.both_modular
#print axioms Paper60.OggPort.Scan.Three.Level80.genus
#print axioms Paper60.OggPort.Scan.Three.Level80.job
#print axioms Paper60.OggPort.Scan.Three.Level80.small_cm
#print axioms Paper60.OggPort.Scan.Three.Level80.trace_bound
#print axioms Paper60.OggPort.Scan.Three.Level80.trace_test
#print axioms Paper60.OggPort.Scan.Three.Level80.valid
#print axioms Paper60.OggPort.Scan.Three.Packed.verify
#print axioms Paper60.OggPort.Scan.Three.individual_cm
#print axioms Paper60.OggPort.Scan.Three.modular_at_prime
#print axioms Paper60.OggPort.Scan.Three.partition
#print axioms Paper60.OggPort.Scan.Three.prime_three
#print axioms Paper60.OggPort.Scan.Three.reduce_residual
#print axioms Paper60.OggPort.Scan.Three.remaining_primes
#print axioms Paper60.OggPort.Scan.Three.solved
#print axioms Paper60.OggPort.Scan.Three.uniform_cm

#print Paper60.OggPort.Scan.both
#check Paper60.OggPort.Scan.Three.Circular.verify
#check Paper60.OggPort.Scan.Three.Level100.both_modular
#check Paper60.OggPort.Scan.Three.Level100.trace_eq
#check Paper60.OggPort.Scan.Three.Level26.both_modular
#check Paper60.OggPort.Scan.Three.Level26.trace_eq
#check Paper60.OggPort.Scan.Three.Level28.both_modular
#check Paper60.OggPort.Scan.Three.Level28.trace_eq
#check Paper60.OggPort.Scan.Three.Level32.both_modular
#check Paper60.OggPort.Scan.Three.Level32.trace_eq
#check Paper60.OggPort.Scan.Three.Level34.both_modular
#check Paper60.OggPort.Scan.Three.Level34.trace_eq
#check Paper60.OggPort.Scan.Three.Level34H2.both_modular
#check Paper60.OggPort.Scan.Three.Level34H2.trace_bound
#check Paper60.OggPort.Scan.Three.Level34H4.both_modular
#check Paper60.OggPort.Scan.Three.Level34H4.trace_bound
#check Paper60.OggPort.Scan.Three.Level38.both_modular
#check Paper60.OggPort.Scan.Three.Level38.trace_eq
#check Paper60.OggPort.Scan.Three.Level40A.both_modular
#check Paper60.OggPort.Scan.Three.Level40A.trace_bound
#check Paper60.OggPort.Scan.Three.Level40B.both_modular
#check Paper60.OggPort.Scan.Three.Level40B.trace_eq
#check Paper60.OggPort.Scan.Three.Level40H4.both_modular
#check Paper60.OggPort.Scan.Three.Level40H4.trace_bound
#check Paper60.OggPort.Scan.Three.Level44.both_modular
#check Paper60.OggPort.Scan.Three.Level44.trace_eq
#check Paper60.OggPort.Scan.Three.Level50.both_modular
#check Paper60.OggPort.Scan.Three.Level50.trace_eq
#check Paper60.OggPort.Scan.Three.Level56A.both_modular
#check Paper60.OggPort.Scan.Three.Level56A.trace_eq
#check Paper60.OggPort.Scan.Three.Level56B.both_modular
#check Paper60.OggPort.Scan.Three.Level56B.trace_eq
#check Paper60.OggPort.Scan.Three.Level56H6.both_modular
#check Paper60.OggPort.Scan.Three.Level56H6.trace_bound
#check Paper60.OggPort.Scan.Three.Level64.both_modular
#check Paper60.OggPort.Scan.Three.Level64.trace_eq
#check Paper60.OggPort.Scan.Three.Level80.both_modular
#check Paper60.OggPort.Scan.Three.Level80.trace_bound
#check Paper60.OggPort.Scan.Three.Packed.verify
#check Paper60.OggPort.Scan.Three.partition
#check Paper60.OggPort.Scan.Three.prime_three
#check Paper60.OggPort.Scan.Three.reduce_residual
#check Paper60.OggPort.Scan.Three.remaining_primes
#check Paper60.OggPort.Scan.Three.solved
