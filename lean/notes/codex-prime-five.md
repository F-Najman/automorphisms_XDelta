# Prime 5 in the Section 8 Hecke tests

Branch `codex/paper60-five` starts at [the prime-3 reduction](codex-prime-three.md)
in `fe837a4`. Work here concerns the residual tests at 5, starting with
levels 36, 42 and 48. The public scan and its imports stay with the integrator.

For each selected subgroup the goal is
`(36 : ℝ) < fullTrace (maskSub _ valid) 5 (by decide)`.
The operator is the square of the Hecke operator at 5 composed with
the inverse diamond. The analytic and Fourier conclusions use
`Three.modular_at_prime` with the individual CM bound.

## Long series

[SectionEightFiveSeries](../companions/gonality/SectionEightFiveSeries.lean)
gives an alternative evaluation of the weight-one Eisenstein series.
For each divisor d, sum the powers of the base at the positive multiples
of d through degree K. The result is independent of the Eisenstein
index i. Multiply by the signed congruence indicator for i and sum over d.
`Five.series_eq` proves equality to the original truncated series by
a bijection and interchange of finite sums. `Five.digits` bounds all
coefficients using the divisor count. This allows the integer product
test in `Three.Packed.verify` to work at the longer precision 5b+1.

In the [prime-3 environment](codex-prime-three.md#replay) compile
`SectionEightFiveSeries.lean` after `SectionEightThreePacked.lean`.
The two series lemmas passed Lean 4.37.0-rc1 and kernel replay.

## Checked at level 36

For the order-two subgroup with mask `0x800000002`, the trace is 50.
[Level36.trace_eq and Level36.modular](../companions/gonality/SectionEightFive36Result.lean)
use a basis of 17 forms, with Sturm bound 72 and coefficients through 360.
The second Eisenstein indices have gcd 1, 2 or 4 with the level.
The more general [fiber_cusp_of_rows](../companions/gonality/SectionEightThreeCusp.lean)
permits arbitrary second indices with a proof of the required fiber
identity for each row. The original `fiber_cusp` follows by specialization.

Reproduce the certificate with
`sage -python -B certificates/eighttrace/three/generate.py --check 36`
from `lean/`. In the joint environment compile the modules with prefix
`SectionEightFive` in order `Series`, `Multi36`, `36`, `36Expansion`, `36Result`.
