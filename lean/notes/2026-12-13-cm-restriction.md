# CM newforms, residual traces and small covers, 13 December 2026

This continues the [primitive character count](2026-12-13-ribet-count.md) on the manuscript at `395e542`. All results use the existing definitions of CM, theta coefficients and analytic automorphisms. The FLT modules belong to this Paper 60 checkout.

## What remains of Proposition 6.1

In `Paper60.CMBridgeWork.IdealCharacters`, [`heckeRibet_iff_transformation_and_modulus`](../Paper60/CMBridgeWork/ThetaForwardCusps.lean) proves that the global statement for every imaginary quadratic field and embedding is equivalent to the following two assertions together.

1. `ThetaTransformationLaw` asks for weight-two slash invariance of the explicit ideal sum on Γ₁(D Norm 𝔣), for primitive characters. The variable D is positive and the field discriminant is −D.
2. [`RibetModulus`](../Paper60/CMBridgeWork/RibetModulus.lean) asks for a matching ideal character on some modulus 𝔣 with D Norm 𝔣 dividing the CM newform level. Matching outside finitely many primes suffices. The modulus need not be minimal.

The second input alone proves the upper bound in Proposition 6.3 and the general cusp-space inequality of §7 above 200 outside the 58 exceptional levels. Both inputs give the full newform count. The comparison with a CM quotient of the Jacobian is separate.

### Analytic direction

* [Series](../Paper60/CMBridgeWork/ThetaForwardSeries.lean) proves the norm identity, absolute convergence, regrouping by norm, holomorphy and the q-expansion. [Cusps](../Paper60/CMBridgeWork/ThetaForwardCusps.lean) proves decay on strips by dominated convergence with the ideal series at 3/2. Under the transformation law this implies vanishing at every cusp.
* [Recurrence](../Paper60/CMBridgeWork/ThetaForward.lean) handles all primes and all indices. [Eigenform](../Paper60/CMBridgeWork/ThetaForwardEigen.lean) uses Sturm at sufficiently large primes, then the diamond action and primes in residue classes, to get the nebentypus and full Hecke equations from the cusp expansion.
* [Newness](../Paper60/CMBridgeWork/ThetaForwardNew.lean) first constructs the associated CM newform at a divisor of the expected level. Character uniqueness and the converse bound give the exact level. A next analytic assignment is to express the ideal sum as lattice sums by ideal class, with the finite character and the different tracked explicitly, and prove the slash transformation. The analytic convergence and Hecke tasks above can be reused.

### Galois direction

The companion namespace is `Paper60.OggPort` with further results under `Ribet`. Use the separate [FLT replay](../companions/ogg-port/README.md#replay).

* [Sign](../companions/ogg-port/CheckRibetSign.lean) identifies the kernel of the quadratic sign with the stabilizer of a square root of −D. Density extends the inert-prime trace equation to every element outside that kernel.
* [Rank two](../Paper60/CMBridgeWork/RibetRestriction.lean) proves conjugation by an element outside the subgroup acts on the restricted image by the adjugate. This makes the restricted image commute. A joint eigenline gives a character, without ordinary irreducibility. [Tate](../companions/ogg-port/CheckRibetTate.lean) realizes this on the actual primitive quotient for each auxiliary prime p. The character is continuous and unramified away from Np. At split primes the two roots come from conjugate values. At inert primes the determinant is the negative of the value at the square of arithmetic Frobenius.
* [Inertia](../companions/ogg-port/CheckRibetInertia.lean) varies p to show every prime of D divides the newform level N, including at 2. Thus D divides 4N and odd D divides N. [Vanishing](../companions/ogg-port/CheckRibetVanishing.lean) expresses the actual CM subspace as a finite sum indexed by fundamental discriminants with D dividing 4N. If all prime divisors of N are 1 modulo 4, every such CM subspace is zero for every character and every intermediate subgroup. This proves the §7 cusp-space inequality for all signed subgroups in that family above 200. No squarefreeness hypothesis is used.
* [Frobenius weights](../companions/ogg-port/CheckRibetWeights.lean) fixes one Frobenius at each rational prime. A bit at each split prime chooses which of the two ideals gets which value. Both labellings give the same trace and determinant. [Rational products](../companions/ogg-port/CheckRibetRational.lean) proves the expected product at every positive rational generator prime to NDp, with the quadratic character and the nebentypus included. This gives the ray identity for positive integers congruent to 1 modulo N and D away from p.
* [Ray descent](../Paper60/CMBridgeWork/RibetRay.lean) extends from products of prime values on an auxiliary modulus 𝔟 to an ideal character of modulus 𝔣. Here 𝔟 is contained in 𝔣 as an ideal, so its support can include extra primes. Only 𝔣 enters the conductor bound.

The next arithmetic assignment is [`Ribet.Reciprocity`](../companions/ogg-port/CheckRibetRay.lean). One must find a consistent labelling and prove the principal-ideal identity for general generators congruent to one modulo 𝔣 together with D Norm 𝔣 dividing N. The character being continuous and unramified at good primes alone does not give the required infinity type or the conductor exponents. `Reciprocity.modulus` proves that this assignment suffices. It is an open hypothesis. All these statements are theorems with their hypotheses visible in Lean.

## Section 7

[`wideTrace`](../Paper60/SectionSeven/ExtraCoverage.lean) proves 25 more strict inequalities. Together with the preceding 42 certificates, this leaves 40 of the earlier 107 full diamond quotients. The [generator and matrix table](../certificates/extra/README.md) include the quotient cases. [`sectionSeven_reduction_extra`](../companions/gonality/SectionSeven.lean) gives the analytic alternative. The remaining `outstandingX0` list is

```text
201 202 205 211 217 218 219 221 223 226
229 233 237 241 244 247 250 257 259 265
269 271 274 277 281 283 289 292 293 298
301 307 313 314 317 331 337 349 353 438
```

This list only concerns the strict trace or gonality inequality. It is independent of the CM condition. The 107 successful entries in Remark 7.3 above 500 are a different set.

## Section 8

* [`Central21.corollary_1_2_at_21`](../Paper60/SectionEight/Central21.lean) proves the full analytic statement at X₁(21) and order 24. It uses an element of order six fixing a point, an element of order four squaring to the deck involution, its centralizer, and the ramification constraints. This is the degree-two cover of the earlier level-21 intermediate curve.
* At X₁(24) the two free deck involutions have nonisomorphic genus-three quotients, hence are not conjugate. Their common centralizer is the [self-normalizing modular subgroup](../Paper60/SectionEight/Central24.lean) of order 16. [`Central80.card_aut_mem`](../Paper60/SectionEight/Central80.lean) excludes 80, 144 and 336 via Sylow stabilizers of branch orbits. Only 16 and 48 remain.
* **Proposed order-48 argument, unchecked.** Let M be the modular subgroup of index three. The action on cosets should give a quotient S₃ with kernel K of order eight. Split according to whether both free deck involutions lie in K. In the first case, study their two disjoint conjugacy classes in the center of K. Identify the commutator of the two matrices in [CentralMatrices24](../Paper60/SectionEight/CentralMatrices24.lean) with the third involution, the diamond ±11. Its parabolic representative with rows (−11,6), (−24,13) fixes the cusp 1/2. In the other case, test the direct product decomposition of M by K and a central involution outside K, then use the centralizer of K to seek a normal subgroup of order three. Check the possible branch signatures individually against Riemann–Hurwitz. A fixed-point count needs containment in the stabilizer, whereas [the existing orbit bound](../Paper60/SectionEight/Central80Orbit.lean) uses equality.

## Replay

Run the [main and companion checks](../README.md#build-and-audit) on the pinned Lean 4.37.0-rc1 environment. The main entry points are `Paper60.CMBridgeWork.ThetaForwardCusps`, `RibetRestriction`, `RibetField`, `RibetRamification`, `RibetRay` (same prefix), `Paper60.SectionSeven.ExtraCoverage`, `Paper60.SectionEight.Central21` and `Paper60.SectionEight.Central80`. The companion uses the new [inertia compatibility patch](../companions/ogg-port/flt-inertia-lean-4.37.patch) for the name of a Mathlib cyclicity theorem.

The local checks used targeted Lake and direct Lean builds with the unchanged large numerical scans cached. The main audit covered 788 reports, the full gonality replay 132, and the FLT audit 462 across 121 modules. The latter was run in two passes, replaying all seven `CheckRibet*` modules against the freshly built dependencies and counting the latest report for each module once. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
