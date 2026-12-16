# Proposition 4.1 and the modularity criterion

16 December 2026 · follows [the integration at levels 42 and 56](2026-12-16-x0-42-56-integration.md) at `705d22947924`. The reference is the working `main.tex` on top of `395e542daef3` (SHA-256 `ab3b30abeae6018f3f2367b1711060b1351777fdff198898d987ce4eaca85b00`), labels `prop:corr` and `thm:criterion`.

## What to import

Use `import CheckPositiveCriterion` in the [FLT companion environment](../companions/ogg-port/README.md#replay). The declarations below are in `Paper60.OggPort`. The levels are positive, the subgroup contains −1 and ℓ is a prime away from N.

| Goal | Declaration | Inputs beyond the general setup |
|---|---|---|
| Part (b) for a prescribed analytic and arithmetic pair | [`proposition41b`](../companions/ogg-port/CheckPositiveProposition.lean) | The strict norm difference, a prescribed lift and the descent relation |
| Part (b) for every arithmetic automorphism and all lifts | [`proposition41b_arithmetic`](../companions/ogg-port/CheckPositiveProposition.lean) | The strict norm difference |
| All three cases, with the same quantifiers | [`proposition41`](../companions/ogg-port/CheckPositiveProposition.lean) | Any one of (a), (b), (c) |
| Modularity from part (b) | [`modular_of_norm_difference`](../companions/ogg-port/CheckPositiveCriterion.lean) | The strict norm difference |
| Modularity from any of the three tests | [`modularityCriterion`](../companions/ogg-port/CheckPositiveCriterion.lean) | Any one of (a), (b), (c) |

In part (b) the exact test is
```lean
((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ
```
The [two sums](../companions/ogg-port/CheckClassicalCMTrace.lean) count oldforms with multiplicity. There is no separate bound on the CM dimension, genus restriction or input about adjoints in the arithmetic conclusions for (b). The compact analytic variants `proposition41b_analytic` and `modularityCriterion_analytic` use genus at least two to descend an arbitrary analytic automorphism. Cases (a) and (c) use the previously checked CM bound on the weight-two cusp space.

## Meaning of the identity

The arithmetic automorphism acts on the Fourier function field over the algebraic closure of ℚ. One compact realization works for **every** lift whose level cyclotomic character is ℓ. For each lift, [`MarkedHeckeIdentity`](../companions/ogg-port/CheckWeightedTrace.lean) gives the equality at every point of the compact complex curve as an equality of divisors, retaining ramification multiplicities. The target realizes `cyclotomicDiamondConj`. This is the paper's normalization with the positive diamond on the output.

[`unmarked_of_marked`](../companions/ogg-port/CheckPositiveCriterion.lean) removes the output diamond and identifies the target with ordinary Galois conjugation. We iterate on the arithmetic automorphisms, using a single lift, and apply [the criterion for iterated Hecke divisors](../companions/ogg-port/CheckMarkedHeckeCriterion.lean). This proves the §5 conclusion without requiring individual formalizations of every auxiliary lemma in the manuscript.

## Why the adjoints are available

1. [Complex chart coefficients](../companions/ogg-port/CheckPositiveChart.lean) and [a finite measurable partition](../companions/ogg-port/CheckPositiveAtlas.lean) give an integral of differential products. The real pairing is symmetric and strictly positive on every nonzero regular differential.
2. [Change of variables with finite fibres](../companions/ogg-port/CheckPositiveArea.lean) follows by decomposing the source into countably many sets of injectivity and using the squared norm of the complex derivative. The [patch calculation](../companions/ogg-port/CheckPositivePatch.lean) and [global transfer](../companions/ogg-port/CheckPositiveTransfer.lean) omit only finite exceptional fibres of measure zero.
3. [Pullback and trace](../companions/ogg-port/CheckPositiveMetricPullback.lean) turn both orders of the correspondence into the same integral upstairs. The result [`positiveCorrespondencePairing`](../companions/ogg-port/CheckPositiveProposition.lean) provides **one** positive real form for all finite correspondences on the given complex function field.
4. Transport the form to [dual coordinates](../companions/ogg-port/CheckPositiveDual.lean) and [period matrices](../companions/ogg-port/CheckPositivePeriod.lean), then [to the arithmetic Tate module](../companions/ogg-port/CheckPositivePeriodArithmetic.lean). In [the resulting trace-preserving representation](../companions/ogg-port/CheckPositiveApplications.lean), the inverse-diamond Hecke operator has adjoint T and every automorphism has adjoint its inverse. This supplies the remaining hypotheses of [`proposition41b_of_adjoints`](../companions/ogg-port/CheckIntersectionApplications.lean).

## Verification

Lean 4.37.0-rc1, Mathlib `31ce06eaadf4`, TauCeti `0f7badd622bd`, FLT `6e837e753555`. The incremental companion audit checked 1,346 reports across 352 modules with cached dependencies. All 19 new modules passed a separate kernel replay. A fresh consumer imported only `CheckPositiveCriterion` and verified the expanded point-divisor statement and the arithmetic modularity test. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The companion audit discovers the files by name. These are separate from the main Lake umbrella.

After the [ordinary replay](../companions/ogg-port/README.md#replay), check the following in the same environment with the companion output on the Lean path.

```lean
import CheckPositiveCriterion
open Paper60.OggPort
#check proposition41b_arithmetic
#check proposition41
#check modularityCriterion
#print axioms proposition41
#print axioms modularityCriterion
```

## Next work

Connect the certified coefficient sums for the remaining §8 cases to the classical norms with their oldform multiplicities. The [remaining order lists](2026-12-16-x0-42-56-integration.md#remaining-cases) are independent. In particular the proof of the general criterion does not exclude order 192 at level 96. Keep the comparison between the cusp-space CM dimension and the geometric Jacobian's CM factor distinct from the numerical bounds.
