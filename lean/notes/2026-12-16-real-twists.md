# Paper 60 · Real quadratic self-twists and Lemma 3.1(a)

16 December 2026 · `codex/paper60-real-twists` · based on `5a6a754f9829`

**Later checkpoint.** [The conductor and intersection proofs](2026-12-16-conductor-intersections.md) settle the first two tasks below and cover all eleven pairs. The estimates here predate those results. See the [updated estimate](2026-12-16-bases-integration.md#planning-estimate).

The [real-twist exclusion](../companions/ogg-port/CheckRealTwistExclusion.lean) is proved. So are [the newform CM criterion](../companions/ogg-port/CheckRealTwistCM.lean) and [both directions of Lemma 3.1(a)](../companions/ogg-port/CheckRealTwistRestriction.lean) for the primitive Tate representations in the paper’s normalization. These address the sign question in the [preceding proof map](2026-12-16-hecke-geometry.md). All declaration names below are in `Paper60.OggPort` unless stated otherwise.

## Remaining effort

These are estimates of comparable historical API costs, rounded to allow for proof search and verification. They exclude the current Opus shift, which owns `Paper60/OpusBases/` and `certificates/opusbases/` in a separate checkout. The middle column of estimates is the snapshot taken before starting the sign question. No paid queue is included.

| Work | [Last integration](2026-12-16-opus-integration.md) | Before this proof | After checking this proof |
| --- | ---: | ---: | ---: |
| Propositions 6.8 and 6.9 numerical scans | $0 | $0 | $0 |
| Independent models and ordinary cases | $50–60 | $50–60 | $50–60 |
| Galois, Hecke and modularity in §§3–5 | $190–230 | $115–160 | $95–135 |
| CM dimensions and Hecke comparisons in §§6–8 | $85–95 | $65–80 | $60–75 |
| Large-level bounds and assembly | $10 | $5–10 | $5–10 |
| Small-level bounds, descent and classification | $125–155 | $125–155 | $125–155 |
| Geometric theorem, corollaries and audit | $45–55 | $45–55 | $45–55 |
| **Subtotal before Ogg** | **$505–605** | **$405–520** | **$380–490** |
| Deferred Ogg comparisons | $175–235 | $175–235 | $175–235 |
| **Overall** | **$680–840** | **$580–755** | **$555–725** |

The new savings are in the Galois argument and matching the two CM trace sums. The large-level row covers assembly only. Its unresolved intersection and CM inputs are charged to the corresponding rows above. As before, a standalone Abramovich proof is outside this route.

## Why the real sign is impossible

For a normalized weight-two eigenform of level N and a positive fundamental discriminant d > 1, `RealTwist.exists_inert_nonzero` finds a prime q away from N and any prescribed finite set B such that the Kronecker symbol (d/q) is −1 and a_q is nonzero. This is stronger than excluding a self-twist for the forms in a particular intermediate curve.

1. Work with the [common kernel](../companions/ogg-port/CheckRealTwistSetup.lean) of the good inert Hecke operators outside B. The [Hecke recurrence](../companions/ogg-port/CheckRealTwistSupport.lean) forces vanishing at every inert index prime to N and the excluded primes. Diamond translates stay in the kernel.
2. Enlarge the modulus to a multiple w of N, d and the excluded primes. The [residue calculation](../companions/ogg-port/CheckRealTwistResidues.lean) gives an inert unit r. Since the character is even, **both** classes ±r are inert. This is the step that distinguishes a real quadratic character from an imaginary one.
3. [Plus periods](../companions/ogg-port/CheckRealTwistPeriod.lean) are injective, and conjugation on their values preserves the common kernel. [Paired rational translations](../companions/ogg-port/CheckRealTwistTranslate.lean) give the needed period calculation at level Nw².
4. [Fourier projection](../companions/ogg-port/CheckRealTwistProjection.lean) onto ±1 has weights conjugate to those for ±r. On the conjugate form the ±r projection vanishes. Injectivity forces the original ±1 projection to vanish, contradicting its nonzero first coefficient.

## What to import

* [CheckRealTwistCM](../companions/ogg-port/CheckRealTwistCM.lean) gives `newform_selfTwist_iff_cm` for every weight-two newform. It upgrades vanishing away from finitely many primes to the predicate `HasCMBy` at all good inert primes. Use `packetCMUpperBound Δ` without any assumption about the sign.
* [CheckRealTwistRestriction](../companions/ogg-port/CheckRealTwistRestriction.lean) gives `existsUnique_classical_primitiveTateBlock`, `irreducible_classical_primitiveTateBlock_on_open` and `primitiveTateBlock_restrictEquiv_iff`. Use a common coefficient isomorphism from ℂ to the algebraic closure of ℚₚ, with p away from the first level. Each nebentypus must be trivial on its own subgroup. The two levels and finite omission sets can differ. The first form must be non-CM. The restriction criterion is for an open normal subgroup of the absolute Galois group. Its conclusion specifies the exact primitive twist level and equality of the holomorphic functions, with a primitive character trivial on that subgroup. Only openness is required for irreducibility.
* [CheckPacketCMBasis](../companions/ogg-port/CheckPacketCMBasis.lean) gives `card_selfTwistCopies_eq_cm` including every old copy. Use the same complex specialization on the primitive packets. [CheckClassicalCMTrace](../companions/ogg-port/CheckClassicalCMTrace.lean) matches both squared-norm sums. The classical descent and trace statements no longer take a real-twist hypothesis.

## Large levels

[SectionSevenModularity](../companions/gonality/SectionSevenModularity.lean) proves the following on the compact analytic curve and on the arithmetic Fourier field over the algebraic closure of ℚ. A signed subgroup contains −1. Index means the index of Δ in the unit group modulo N.

* `modular_above6912` covers every signed Δ when N > 6912.
* `xOne_analytic_modular_above200` and `xOne_modular_above200` cover X₁ for N > 200 outside the [58 levels](../Paper60/Levels.lean) in `exactLevels`.
* `modular_intermediate_above200` covers signed Δ of index at least two in that same range, apart from the eleven pairs below. `mem_intermediatePointCountFailures_iff` proves that these are exactly the failures of this point-count test in that range.

| N | Indices |
| ---: | --- |
| 204, 222, 270, 630 | 2 |
| 210 | 2, 3, 4, 5, 6 |
| 420 | 2, 3 |

Failure of a bound does not imply an exceptional automorphism. The index-one case is X₀, for which the previous squarefree results still apply. The test only uses the comparison `StrictTraceIntersection` when the point count fails. The 58 CM levels are a different list.

## Next independent proofs

1. **Finite intersections.** Establish the geometric intersection formula in `StrictTraceIntersection` for the two Hecke translates. `modular_above200_both` then treats every signed subgroup outside the 58 levels. Proposition 4.1(b) also needs compatible adjoints or the equivalent quotient comparison.
2. **Lemma 3.1(b).** Prove the twist conductor bound for the actual representations. This addresses `StrongTwistsFactor` for every prescribed lift. The new equivalence in (a) identifies the primitive twist and its exact level, but does not bound the conductor of the twisting character.
3. **Finite CM cases.** Apply the checked trace sums to the remaining levels. Keep the final comparison with the global marked moduli model separate. Coordinate any edits to the ordinary base and cover computations with Opus.

## Verification

Lean 4.37.0-rc1, TauCeti `0f7badd622bd`, FLT `6e837e753555`. The incremental audit with previously compiled dependencies checked 1,061 reports across 261 ordinary companion modules. Separate Lean kernel replay succeeded on all 11 changed ordinary modules. The joint build with Paper 63 checked 725 reports across 204 modules, including 14 in `SectionSevenModularity`, which also passed separate kernel replay. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Follow the [ordinary replay](../companions/ogg-port/README.md#replay) and [joint replay](2026-12-16-hecke-geometry.md#replay). The FLT and joint results live in the companion builds, outside the main Lake umbrella.
