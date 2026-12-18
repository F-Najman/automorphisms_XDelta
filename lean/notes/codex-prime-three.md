# Prime 3 in the Section 8 Hecke tests

Branch `codex/paper60-three` starts at [the prime-2 reduction](codex-mixed-traces.md)
in `ea89f4c`. Public imports, the scan and its counts remain with the integrator.

## Results

In `Paper60.OggPort.Scan.Three.Level<tag>` the quantity being tested is
`fullTrace (maskSub _ valid) 3 (by decide)`. The test requires a value
strictly greater than 16. Together the [joint file](../certificates/eighttrace/three/JointThree.lean)
and the [level transfer](../certificates/eighttrace/three/ThreeTransfer.lean)
check membership in `traceJobs` for each row below, prove `TraceTest` and give `both_modular`.
This includes modularity of every analytic automorphism and Fourier
modularity for every embedding of the algebraic closure of ℚ into ℂ.

| Tag | Subgroup mask | Order | Genus | Trace | Proof |
| --- | --- | ---: | ---: | ---: | --- |
| 26 | `0x2000002` | 2 | 10 | 28 | Basis |
| 28 | `0x8000002` | 2 | 10 | 22 | Basis |
| 32 | `0x80000002` | 2 | 17 | 48 | Basis |
| 34H2 | `0x200000002` | 2 | 21 | ≥ 20 | Inclusion from 34 |
| 34H4 | `0x200202002` | 4 | 9 | ≥ 20 | Inclusion from 34 |
| 34 | `0x20228a202` | 8 | 5 | 20 | Basis |
| 38 | `0x2088000882` | 6 | 10 | 40 | Basis |
| 40A | `0x8020000802` | 4 | 13 | ≥ 24 | Rank 8 |
| 40H4 | `0x8080000202` | 4 | 13 | ≥ 24 | Inclusion from 40B |
| 40B | `0x8280820282` | 8 | 7 | 24 | Basis |
| 44 | `0x80000a00002` | 4 | 16 | 46 | Basis |
| 50 | `0x2080000000082` | 4 | 22 | 62 | Basis |
| 56A | `0x80828282828202` | 12 | 11 | 40 | Basis |
| 56H6 | `0x80800082000202` | 6 | 21 | ≥ 40 | Inclusion from 56A |
| 56B | `0x800a002800a002` | 8 | 13 | 40 | Basis |
| 64 | `0x8002800280028002` | 8 | 13 | 24 | Basis |
| 80 | `0x82808202828280820282` | 16 | 15 | ≥ 24 | Transfer from 40B |
| 100 | `0x80a0280a0280a0280a0280a02` | 20 | 13 | 28 | Basis |

The [reduction](../certificates/eighttrace/three/PrimeThree.lean)
combines these results with the level-63 and other prime-2 certificates.
`Three.prime_three` proves both conclusions for every prime-3 entry of
`residualJobs`. These 13 independent cases account for 18 rows of the
[work list](../certificates/eightpairs/open-jobs.csv) after four
subgroup inclusions and one level transfer.

Apply `Three.reduce_residual` to a goal of type `Scan.ResidualTraces`.
The remaining premise concerns only `Three.outstanding`. The theorems
`Three.partition` and `Three.remaining_primes` check that 16 independent
jobs remain on this branch, 14 at 5 and two at 7.

## Proof

When the second Eisenstein index has gcd 2 with the level, the
identity multiplier acts by negation modulo 2. Thus the first beta sum
vanishes at the problematic cusps. The existing `Eisen.Paired.quad_cusp`
applies with partner `id`.

The [fiber criterion](../companions/gonality/SectionEightThreeCusp.lean)
also allows a third gcd. Group the terms by second index j. The extra
term at a nonunit cusp can occur only when the lower-left residue c
divides j. The first beta sum then involves a multiple of an annihilator
of c, hence of j. Check vanishing of the weighted beta sums on this
finite set.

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
coefficient equality. The longer computations use this method.

[The cyclic convolution proof](../companions/gonality/SectionEightThreeCircular.lean)
uses the modulus `R^N - 1` at the zero cusp to encode addition modulo
the level. For 56B the subgroup modulo sign is a Klein four group.
[The permutation lemma](../companions/gonality/SectionEightThreePerm.lean)
proves invariance by reindexing with the involution for each element.

## Replay

[Endpoints.lean](../certificates/eighttrace/three/Endpoints.lean) checks the
theorem statements and prints the definition of `Scan.both`. The axiom
check from `verify.sh`, applied to this file, returned 376 reports using
only `propext`, `Classical.choice` and `Quot.sound`. This was a focused
build. The public scan still needs integration.

From `lean/` run `sage -python -B certificates/eighttrace/three/generate.py --check`.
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
The script also writes a private `ThreeTransfer.lean` with the original
proof of `fullTrace_of_dvd` from `SectionEightTraceDivisor`. For a focused
replay, use this copy for the `ThreeTransfer` step below.

Allow enough memory for the level-100 proofs. On this host the
expansion used about 32 GiB at peak and took 12 minutes. The preceding
data file took about 35 minutes. Replay these sequentially.

With the joint environment, the mixed modules and `PrimeTwo` available,
compile from `lean/` as follows.

```bash
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
cd companions/gonality
for part in Packed Fiber Circular CM Trace Cusp Perm; do
  m=SectionEightThree$part
  lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"
done
for tag in 26 28 32 34 38 40A 40B 44 50 56A 56B 64 100; do
  case "$tag" in
    28|40B|44|56A|56B|100) level=Multi${tag%[AB]} ;;
    *) level=Level${tag%[AB]} ;;
  esac
  for part in "$level" "$tag" "${tag}Expansion" "${tag}Result"; do
    m=SectionEightThree$part
    if test ! -f "$out/$m.olean"; then
      lean -j1 -s65536 -o "$out/$m.olean" "$m.lean"
    fi
  done
done
cd ../../certificates/eighttrace/three
for m in JointThree ThreeTransfer PrimeThree; do
  lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"
done
lean -j2 -s65536 Endpoints.lean
```
