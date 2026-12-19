# Prime 5 in the Section 8 Hecke tests

[Mordell replay commands, dependencies and Euler paths](codex-mordell-replay.md)

Branch `codex/paper60-five` starts at [the prime-3 reduction](codex-prime-three.md)
in `fe837a4`. Work here concerns the residual tests at 5, covering
levels 36, 42, 48 and 72. The public scan and its imports stay with the integrator.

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

## Results

In `Paper60.OggPort.Scan.Five.Level<tag>` the direct certificates prove
`trace_eq`. Eight dependent cases use `trace_bound`. For all 14,
[JointFive.lean](../certificates/eighttrace/five/JointFive.lean) checks
membership in `traceJobs`, proves `TraceTest` and supplies `both_modular`.

| Tag | Subgroup mask | Order | Genus | Trace at 5 | Proof |
| --- | --- | ---: | ---: | ---: | --- |
| 36 | `0x800000002` | 2 | 17 | 50 | Basis |
| 42 | `0x20020002002` | 4 | 13 | 48 | Basis |
| 42H2 | `0x20000000002` | 2 | 25 | ≥ 48 | Inclusion from 42 |
| 48A | `0x800080020002` | 4 | 19 | 84 | Basis |
| 48B | `0x820000000082` | 4 | 19 | 84 | Basis |
| 48H2 | `0x800000000002` | 2 | 37 | ≥ 84 | Inclusion from 48A |
| 72A | `0x820082820082820082` | 12 | 13 | 52 | Basis |
| 72B | `0x8000a00028000a0002` | 8 | 21 | 84 | Basis |
| 72H4A | `0x800000002800000002` | 4 | 41 | ≥ 84 | Inclusion from 72B |
| 72H4B | `0x800020000000080002` | 4 | 49 | ≥ 84 | Inclusion from 72B |
| 72H4C | `0x800080000000020002` | 4 | 49 | ≥ 52 | Inclusion from 72A |
| 84H8 | `0x8008000800a0020002002` | 8 | 31 | ≥ 48 | Transfer from 42 |
| 144H16 | `0x8000a00028000a00028000a00028000a0002` | 16 | 49 | ≥ 84 | Transfer from 72B |
| 144H24 | `0x820082820082820082820082820082820082` | 24 | 29 | ≥ 52 | Transfer from 72A |

`Five.level72` takes just membership of a level-72 entry in `traceJobs`.
It verifies the complete list of five entries and supplies mask validity,
the trace test and both modularity conclusions. At level 144 the two
transfers leave the independent trace and the separate norm difference open.

[PrimeFive.lean](../certificates/eighttrace/five/PrimeFive.lean) gives
`Five.reduce_residual` for the `Scan.ResidualTraces` premise. The remaining
hypothesis concerns `Five.outstanding`. The partition theorem checks that
six independent tests have been removed from `Three.outstanding`, leaving
eight at 5 and two at 7. The dependent cases do not change this count.

## Proof and replay

At levels 36, 42 and 48 respectively the Sturm bounds are 72, 48 and 64.
All products use a unit first index. For the second index the possible
gcds beyond 1 and 2 are 4 at level 36, both 3 and 7 at level 42, and 3
at level 48. The [row criterion](../companions/gonality/SectionEightThreeCusp.lean)
`Eisen.fiber_cusp_of_rows` takes the fiber identity separately for each
row. The original `fiber_cusp` follows by specialization.

The level-72 calculations share [the period and fiber identities](../companions/gonality/SectionEightFiveMulti72.lean)
for gcds 1, 2, 3 and 9. In [72A](../companions/gonality/SectionEightFive72AResult.lean)
the powers of 7 generate the subgroup modulo sign. The Sturm bound
is 48 and the proof uses coefficients through degree 240. In
[72B](../companions/gonality/SectionEightFive72BResult.lean) the quotient
by sign is a Klein four group. The classes 1, 17, 19, 35 act on each
block by involutions, checked with `Eisen.invariant_perms`. The bound is
72 and the proof goes through degree 360.

Run `sage -python -B certificates/eighttrace/three/generate.py --check`
from `lean/` to reproduce all 13 prime-3 and six prime-5 certificates.
Sage also compares the characteristic polynomials with modular symbols.
Lean checks the numerical data with `decide +kernel`.

Use the focused environment from the [prime-3 replay](codex-prime-three.md#replay)
with the updated `SectionEightThreeCusp` and the path containing `PrimeThree`
on `LEAN_PATH`. From `lean/` run

```bash
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
cd companions/gonality
for part in Series Multi36 Multi42 Multi48 Multi72 \
    36 36Expansion 36Result 42 42Expansion 42Result \
    48A 48AExpansion 48AResult 48B 48BExpansion 48BResult \
    72A 72AExpansion 72AResult 72B 72BExpansion 72BResult; do
  m=SectionEightFive$part
  lean -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
cd ../../certificates/eighttrace/five
for m in JointFive PrimeFive; do
  lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"
done
lean -j2 -s65536 Endpoints.lean
```

On this host the largest single step was the order-eight basis check,
about 20 minutes. Its separate expansion check used about 27 GiB at peak.
The focused build checked all 212 reports in
[Endpoints.lean](../certificates/eighttrace/five/Endpoints.lean) against
the allowed axioms `propext`, `Classical.choice` and `Quot.sound`.
