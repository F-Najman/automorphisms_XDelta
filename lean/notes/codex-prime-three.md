# Prime 3 in the Section 8 Hecke tests

Branch `codex/paper60-three` starts at [the prime-2 reduction](codex-mixed-traces.md)
in `ea89f4c`. Public imports, the scan and its counts remain with the integrator.

## Results

In `Paper60.OggPort.Scan.Three.Level<tag>` the quantity being tested is
`fullTrace (maskSub _ valid) 3 (by decide)`. The test requires a value
strictly greater than 16. The [joint file](../certificates/eighttrace/three/JointThree.lean)
checks each entry in `traceJobs`, proves `TraceTest` and gives `both_modular`.
This includes modularity of every analytic automorphism and Fourier
modularity for every embedding of the algebraic closure of ℚ into ℂ.

| Tag | Subgroup mask | Order | Genus | Trace | Proof |
| --- | --- | ---: | ---: | ---: | --- |
| 26 | `0x2000002` | 2 | 10 | 28 | Basis |
| 32 | `0x80000002` | 2 | 17 | 48 | Basis |
| 34 | `0x20228a202` | 8 | 5 | 20 | Basis |
| 34H2 | `0x200000002` | 2 | 21 | ≥ 20 | Inclusion |
| 34H4 | `0x200202002` | 4 | 9 | ≥ 20 | Inclusion |
| 38 | `0x2088000882` | 6 | 10 | 40 | Basis |
| 40A | `0x8020000802` | 4 | 13 | ≥ 24 | Rank 8 |

## Proof

At these even levels the second Eisenstein index may have gcd 2 with
the level. The identity multiplier fixes that index and acts by negation
modulo 2. Thus the first beta sum vanishes at the problematic cusps.
The existing `Eisen.Paired.quad_cusp` applies with partner `id`.

[The general trace proof](../companions/gonality/SectionEightThreeTrace.lean)
works at any good prime `p`. It checks the Hecke and inverse diamond
matrices through the Sturm bound `b`, using coefficients up to `p*b`.
A pivot minor proves independence. The stable subspace gives a lower
bound, with equality if its dimension equals the genus.
[The CM estimates](../companions/gonality/SectionEightThreeCM.lean)
use the uniform character score for levels passing the small-level
test and a separate mask check at flagged levels.

[The integer evaluation proof](../companions/gonality/SectionEightThreePacked.lean)
checks a product of series through degree `k-1` by evaluating at
`R = 2^80` modulo `R^k`. Bounds on the input coefficients, the weights
and the claimed coefficients force each difference to have absolute
value less than `R`. Successive division by `R` then recovers every
coefficient equality. Levels 32 and 40A use this method.

## Replay

From `lean/` run `sage -python -B certificates/eighttrace/three/generate.py --check 34`
and similarly for the other direct tags.
The [generator](../certificates/eighttrace/three/generate.py) compares
characteristic polynomials with modular symbols. Lean verifies the
certificates independently using `decide +kernel`.

The local verification uses Lean 4.37.0-rc1 and the
[focused joint environment](codex-mixed-traces.md#replay). In that
private build, run `python3 -B certificates/eighttrace/three/focused.py SRC OUT`
on the focused source tree and compile the resulting
`Paper60/SectionSeven/CM.lean` in place of its shorter excerpt.
This restores the original theorem
`cm_inequality_gammaDelta_of_character_bounds` alongside its private
lemmas. The complete companion build already has this theorem.

With the joint environment and the previous mixed modules available,
compile from `lean/` as follows.

```bash
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
cd companions/gonality
for part in Packed CM Trace; do
  m=SectionEightThree$part
  lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"
done
for tag in 26 32 34 38 40A; do
  for part in "Level${tag%A}" "$tag" "${tag}Expansion" "${tag}Result"; do
    m=SectionEightThree$part
    lean -j1 -s65536 -o "$out/$m.olean" "$m.lean"
  done
done
cd ../../certificates/eighttrace/three
lean -j2 -s65536 -o "$out/JointThree.olean" JointThree.lean
```
