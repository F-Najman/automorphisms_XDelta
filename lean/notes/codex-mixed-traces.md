# Mixed Eisenstein tests at 2

This work continues the [level 63 proofs](codex-63-results.md) on
`codex/paper60-mixed-traces`, based on `075cf20`. The joint imports,
global lists and published counts remain with the integrator.

## Verified traces

In `Paper60.OggPort.Scan.Mixed.Level<tag>`, the theorem `trace_eq`
computes `fullTrace (maskSub _ valid) 2 (by decide)`. Each `modular`
concludes both analytic modularity and Fourier modularity for every
embedding of the algebraic closure of ℚ into ℂ.

| Tag | Mask | Subgroup order | Genus | Trace |
| --- | --- | ---: | ---: | ---: |
| 33 | `0x100800402` | 4 | 11 | 29 |
| 35A | `0x428402142` | 8 | 7 | 21 |
| 35B | `0x4a5090a52` | 12 | 5 | 17 |
| 39A | `0x4482004122` | 8 | 9 | 27 |
| 39B | `0x4822c34412` | 12 | 5 | 13 |
| 45 | `0x1020140a0102` | 8 | 11 | 27 |

The [joint checks](../certificates/eighttrace/mixed/JointMixed.lean)
include `TraceTest` and `both` for the six direct subgroups above
and the four subgroups below. Each row has its own CM estimate.
The trace lower bounds follow by `fullTrace_antitone`.

| Tag | Mask | Genus | Source | Lower bound |
| --- | --- | ---: | --- | ---: |
| 35H6 | `0x401090802` | 9 | 35B | 17 |
| 35H4 | `0x420000042` | 13 | 35A | 21 |
| 39H6 | `0x4000c30002` | 9 | 39B | 13 |
| 39H4 | `0x4002004002` | 17 | 39A | 27 |

## Subgroup of order 18 at level 57

The theorem `Level57B.trace_bound` gives a trace of at least 13 on the
genus-9 space for mask `0x1a60a0132014196`. The rank-8 invariant family
suffices to prove `Level57B.modular` since 13 exceeds 9. The orbit length
modulo sign is 9. Group the terms by nonunit second index and use
[cancellation of the weights](../companions/gonality/SectionEightMixedBalanced.lean)
in each group.

## Construction

[The generator](../certificates/eighttrace/mixed/generate.py) computes
a basis using paired products with the second index possibly noninvertible.
At a cusp where the lower-left residue divides the second index, the
half-turn fixes that index and negates the first beta sum. The resulting
[cancellation](../companions/gonality/SectionEightMixedCusp.lean) reduces
cuspidality to two finite identities. At unit cusps use the
[pushforward over fibers](../companions/gonality/SectionEightMixedConstants.lean).

The [trace theorem](../companions/gonality/SectionEightMixedTrace.lean)
uses the pivot minor and the genus to prove that the forms give a basis.
The [CM estimates](../companions/gonality/SectionEightMixedCM.lean) at
35 use the uniform score. For flagged levels we check individual masks.

## Replay

From `lean/` run `sage -python -B certificates/eighttrace/mixed/generate.py --check 35A`
and similarly for each checked tag. The Sage calculation also compares
characteristic polynomials with the plus part of the cuspidal modular
symbols, checking divisibility at 57. The Lean proofs check the integer data independently.

The local Lean 4.37.0-rc1 replay uses the [focused joint setup](codex-63-results.md#joint-verification),
with `SectionEightEisen63Constants`, `SectionEightEisenExact`,
`SectionEightEisenCycle`, `SectionEightEisenPeriods`, `CheckScanCriterion`,
`CheckScanPerDelta` and `CheckEightScan` available. In a complete joint
environment compile from `lean/` with the following commands.

```bash
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
cd companions/gonality
for part in Arithmetic Constants Cusp Levels Balanced 57Level CM Trace; do
  m=SectionEightMixed$part
  lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"
done
for tag in 33 35A 35B 39A 39B 45 57B; do
  for suffix in '' Expansion Result; do
    m=SectionEightMixed$tag$suffix
    lean -j1 -s65536 -o "$out/$m.olean" "$m.lean"
  done
done
cd ../../certificates/eighttrace/mixed
lean -j2 -s65536 -o "$out/JointMixed.olean" JointMixed.lean
```

For the focused build, `python3 -B certificates/eighttrace/mixed/focused.py OUT`
from `lean/` writes the job-list excerpt including `fullTrace_antitone` to
a private source directory. Compile it there as `SectionEightEisenReduction`.
The normal joint build uses the full module.

All reported axioms are among `propext`, `Classical.choice` and `Quot.sound`.
