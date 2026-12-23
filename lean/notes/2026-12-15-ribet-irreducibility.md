# Ribet irreducibility and Table 1 at levels 32 and 40

15 December 2026 · base `f525410` · [status](../STATUS.md) · [handoff](../HANDOFF.md)

## Arithmetic scope

The [Ribet comparison](../companions/ogg-port/CheckPrimitiveIrreducibilityComplete.lean) imports the pinned theorem `RibetIrr.irreducible_of_point_of_not_dvd`. The bridge `ribetIrreducibilityOfHeckePoint` supplies the exact hypothesis of [the integral-model argument](../companions/ogg-port/CheckPrimitiveIrreducibilityRibet.lean). The finite set for the Hecke point includes the Tate prime and every prime dividing the level. At each remaining good prime ℓ the determinant in the Frobenius polynomial is ℓ.

| Declaration in Paper60.OggPort | What Lean proves |
|---|---|
| `irreducible_of_trivialPrimitivePacket` | For a primitive weight-two form of trivial nebentypus at level N and a prime p away from N, the corresponding Tate eigenspace is irreducible over the algebraic closure of the p-adics. The subgroup, finite omission set and specialization are arbitrary. |
| `irreducible_on_open_of_squarefree_trivialPrimitivePacket` | At squarefree N the same eigenspace stays irreducible on every open subgroup of the absolute Galois group. The proof uses the checked quadratic self-twist obstruction. |
| `squarefreeTopPrimitivePacket_irreducible_on_open` | The conclusion holds at each lower primitive level dividing the squarefree ambient level M on X₀(M), when p does not divide M. |
| `exists_squarefreeTop_stronglyIrreducibleCoordinates` | With p in the finite omission set, one choice of coordinates gives all rank-two copies with their multiplicities, simultaneous Hecke, diamond and Galois actions, and irreducibility on every open subgroup. |
| `squarefreeTopNonCMJacobianRealization_of_twists` | The conductor condition on these blocks suffices for the Section 3 realization with no CM summands. |

The full diamond quotient has trivial nebentypus at every lower level. The result does not cover general nontrivial nebentypus. The strong irreducibility conclusion uses squarefreeness. The general non-CM quotient and marked geometric comparisons in Corollary 3.4 and Proposition 3.5 remain open.

## Next conductor problem

**Update.** The [two-form twist and realization proofs](2026-12-15-specialization.md#squarefree-twists-and-the-section-3-applications) settle the squarefree X₀ problem below. The earlier account records the input at this checkpoint.

Start with [CheckSquarefreeQuadraticConductor](../companions/ogg-port/CheckSquarefreeQuadraticConductor.lean). The declaration `exists_squarefreeTop_nonCMRealization_of_quadratic_conductor` constructs primitive coordinates and proves the implication from `TopQuadraticConductorBound` to `HasTopNonCMRealization` for those coordinates. It does **not** assert the conductor bound.

The determinants of two primitive constituents are both cyclotomic. Taking determinants gives χ² = 1 for any twisting character χ. Its continuity follows from the actual Tate matrices. Schur's lemma on the open kernel excludes a nontrivial self-twist. Kronecker–Weber then gives a primitive quadratic Dirichlet character ε of level m. If m divides M, reduction of cyclotomic units gives the required kernel inclusion.

**Remaining assertion.** Given two distinct Hecke characters of X₀(M), a primitive quadratic ε of conductor m > 1, and an equivalence after twisting the first arithmetic block by ε, prove m divides M. The current Lean condition uses ε with values in the algebraic closure of the p-adics. The lower primitive levels can be different.

A useful first target is a classical theorem for two possibly different trivial-character newforms of squarefree levels dividing M. Start from the [squarefree self-twist calculation](../Paper60/CharacterHeckeWork/CMNext/SquarefreeTwist.lean) and check which Fricke and oldform arguments still apply when the target form changes. For the arithmetic comparison use [the primitive twist converse](../companions/ogg-port/CheckPrimitiveDirichletTwistConverse.lean). Track the **given** character, since an existence theorem supplying a twist alone does not identify its conductor. The [local conductor result](../Paper60/SectionThreeNewformConductors.lean) offers another route under compatible Weil–Deligne data. Coordinate that input with the Ogg formalization.

## Table 1

* [Row 10 at level 32](../certificates/row32/README.md) uses the cusp stabilizer and a Klein four fixed-point bound. The two remaining larger orders 64 and 96 are impossible.
* [Row 17 at level 40](../certificates/row40/README.md) uses weight-two eta quotients, Sturm bounds, canonical quadrics and projective stabilizers. The attached generators reproduce the input data.

Both compact analytic curves have genus five and exactly 32 automorphisms, all modular. The [inventory](../STATUS.md#table-1-at-levels-32-and-40) lists the 19 settled and 23 remaining indices.

## Replay

Run the [main build and audit](../README.md#build-and-audit) and the [separate FLT replay](../companions/ogg-port/README.md#replay). The main audit checked 1,385 declarations after rebuilding the 31 new row modules and the umbrella against cached dependencies. The companion audit checked 581 axiom reports across 149 modules. The local run scheduled independent modules in parallel with the same per-module checks as `audit.py`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

The seventh [FLT patch](../companions/ogg-port/flt-ribet-lean-4.37.patch) changes 100 source files at the existing pin. It disambiguates three FLT names shared with Tau Ceti. The FLT copies are `Representation.fltBaseChange`, `Representation.flt_span_range_eq_top_of_isIrreducible` and `ValuationSubring.flt_algebraMap_integralClosure_mem`. The two quotient-ring reducedness proofs now follow from tensor reducedness at the residue field. The pinned Ribet theorem retains its original statement and name. Its dependency graph has 4,934 modules. The union of the companion dependencies has 6,557, up from 5,286. The build reused existing objects. All 6,557 source files matched a fresh preparation and rerunning preparation succeeded.

A joint import of `CheckSquarefreeQuadraticConductor` with `CheckRibetComplete` and the focused main modules in the earlier import test passed all seven endpoint checks, including Proposition 6.3 and the Section 7 CM bound. The [separate issue with the full umbrella import](2026-12-15-ordinary.md#combining-imports) remains. Use focused imports for comparisons.

## Planning estimate

On the historical paid-worker scale, I would revise the [previous Codex estimate](2026-12-15-ordinary-costs.md) as follows. The figures are planning allowances with substantial uncertainty, independent of actual API charges.

| Work remaining | At f525410 | Current |
|---|---:|---:|
| Numerical scans in Propositions 6.8 and 6.9 | $0 | $0 |
| Independent models and proofs | $100 | $100 |
| Galois action, Hecke and modularity in §§3–5 | $450 | $385 |
| CM dimensions and Hecke certificates in §§6–8 | $95 | $95 |
| Large-level assembly | $10 | $10 |
| Small-level bounds, specialization and descent | $410 | $380 |
| Geometric theorem, corollaries and audit | $80 | $80 |
| **Before Ogg comparisons** | **$1,145** | **$1,050** |
| Ogg comparisons, deferred | $400 | $400 |
| **Total** | **$1,545** | **$1,450** |

The $65 adjustment covers the Ribet port, restriction and conductor reduction together. The $30 adjustment uses the earlier $15 allowance per completed analytic row. The main uncertainties remain the general non-CM realization, specialization and the geometric comparisons. A standalone Abramovich proof remains outside this estimate.
