# Paper 60 theorem status

[Agent handoff and priorities](HANDOFF.md) · [Previous level-30 cost estimates](notes/2026-12-15-costs.md)

This page records the scope of the Lean development. **Proved** refers to the stated Lean result, with its documented model and scope. **Conditional** means that the proof still requires a named mathematical input. The final target is Theorem 1.1 over the algebraic closure of ℚ, together with the corollaries and the numbered supporting results in the working manuscript. [Main analytic target](Paper60/MainStatement.lean) · [Audit](Audit.lean)

| Area | Checked results | Work still open |
| --- | --- | --- |
| Theorem 1.1 and §9 | Nonmodular automorphisms exist on all five exceptional compact analytic curves. The modular subgroup has index two in each case. At the intermediate level 63, the genus is 9, the orders are 96 and 48, and the quotient by the central diamond is isomorphic to S₄ × C₂. [Five cases](Paper60/ExceptionalPositiveWork/Five.lean) · [Index two](Paper60/NextCountsWork/FiveCounts.lean) · [Proposition 9.1](Paper60/Level63Proposition91.lean) | Prove the exclusion for every other curve and transport the complete classification to the geometric model. |
| Remark 9.3, level 37 | **Proved** [exact order 21](Paper60/Yang37Exact.lean) for the difference of any two distinct points in the same fibre above zero or infinity on the compact analytic intermediate curve. The restricted Yang comparison holds for every multiple of the chosen upstairs divisor. | Transport to the algebraic Jacobian belongs to the geometric comparison. |
| §§3–4, Galois and Hecke | Actual primitive rank-two Tate quotients have the paper’s Frobenius polynomial, determinant and good-prime unramifiedness. Each oldform block is a Galois-equivariant sum of the expected number of copies when the primitive block is irreducible. The geometric degeneracy maps give exact copies for squarefree coprime level ratios and decompose the entire Tate module at squarefree ambient level. Both twist directions in Lemma 3.1(a) and the cyclotomic factorization of finite-order characters are checked under the stated irreducibility hypotheses. [Primitive quotient](companions/ogg-port/CheckPrimitiveNewformRepresentationConjugate.lean) · [Oldform copies](companions/ogg-port/CheckGoodFrobeniusDensity.lean) · [Squarefree decomposition](companions/ogg-port/CheckSquarefreeFullTateDecomposition.lean) · [Twist equivalence](companions/ogg-port/CheckPrimitiveDirichletTwistConverse.lean) | Supply ordinary irreducibility of the primitive blocks, exclude nontrivial self-twists in the general non-CM family and prove the twist conductor bound on the actual representations. |
| Corollary 3.4 and Proposition 3.5 | **Conditional.** On the stated Fourier model the cyclotomic descent and diamond conjugation checks use `NonCMJacobianRealization`. The exact arithmetic Tate rank is twice the analytic genus. Rank-nullity now derives the non-CM multiplicity from the dimension of a surjective CM quotient. At squarefree level on the full diamond quotient, the actual all-non-CM realization is assembled from the geometric coordinates under the explicit Ribet and twist conductor inputs. The marked Picard identity uses the resulting data and the checked Hecke normalization. [Input structure](companions/ogg-port/CheckCorollary34.lean) · [Exact Tate rank](companions/ogg-port/CheckArithmeticTateGenusRank.lean) · [Squarefree realization](companions/ogg-port/CheckSquarefreeNonCMRealization.lean) · [Assembly](companions/ogg-port/CheckSectionThreeCMRank.lean) | Discharge the representation and CM inputs. Finish the global comparisons for the geometric marked curve, correspondences, and Proposition 4.1. |
| §5, modularity criterion | **Proved** for the marked orbifold equivalence. The non-CM kernel comparison and the Hecke-chain arithmetic have checked endpoints. [Marked equivalence](Paper60/CMScanWork/MarkedIff.lean) · [Chain arithmetic](Paper60/IndependentWork/HeckeChainsArithmetic/Result.lean) | Prove the CM isogeny argument, transport the chain multiplicities and show preservation of the cusps and elliptic markings from the geometric correspondence criteria. |
| §6, CM and numerical scans | **Proved** the primitive [character count](notes/2026-12-13-ribet-count.md), the [theta transformation law](Paper60/CMBridgeWork/ThetaTransformation.lean), [exact newness at squarefree predicted levels](Paper60/CMBridgeWork/ThetaPrimitiveLevel.lean) and the [CM lower bound](Paper60/CMBridgeWork/ThetaLower.lean) for D > 4 dividing N. The scans in [6.8](Paper60/FullScanWork/Full68.lean) and [6.9](Paper60/FullScanWork/Global69Bound.lean) are exhaustive. | The [global Proposition 6.1](companions/ogg-port/CheckRibetEquivalence.lean) is equivalent to the bounded arithmetic converse. Prove [ordinarity and the remaining local exponents](notes/2026-12-15-theta-ray.md) to obtain the general CM count and upper bound in 6.3. The Jacobian comparison remains separate. |
| §7, levels above 200 | **Proved** the strict trace or complex gonality inequality for every proper signed subgroup and all full diamond quotients ([`sectionSeven_complete`](companions/gonality/SectionSeven.lean), [numerical coverage](Paper60/SectionSeven/Brandt/Coverage.lean)). [25 more certificates](certificates/extra/README.md) supplement the preceding 42, and [quaternionic theta series](notes/2026-12-15-brandt-traces.md) settle all 40 levels left by them. The cusp-space CM inequality holds for [squarefree X₀](Paper60/SectionSeven/CM.lean) and [all intermediate subgroups when every prime factor is 1 modulo 4](companions/ogg-port/CheckRibetVanishing.lean). | The [general CM inequality](Paper60/SectionSeven/Ribet.lean) outside the 58 exceptional levels still needs the good-prime converse with a modulus bound. Link these estimates to the correspondence identity. |
| §8, levels 13–200 | Of the 1,449 signed subgroups of genus at least two, exactly 978 pass the point-count estimate. At least 979 satisfy the strict gonality or trace inequality including the trace at 105. [Subgroup count](Paper60/SectionEight/PointCount.lean) · [Geometric statement](companions/gonality/SectionEight.lean) | The paper counts 1,362 curves satisfying a full criterion. Its count includes CM and other branches. These two counts measure different things. |
| Corollary 1.2 and small models | **Proved** for the compact analytic curves [X₁(13), X₁(16), X₁(18)](Paper60/ClaudeWork/CorollaryX1Small.lean), [X₁(20)](Paper60/X20ModelWork/Classification.lean), [X₁(21)](Paper60/SectionEight/Central21.lean), [X₁(22)](Paper60/SectionEight/DiamondClassification.lean), [X₁(24)](Paper60/SectionEight/Central48Classification.lean) and [X₁(30)](Paper60/Row30/Classification.lean), with orders 12, 8, 12, 16, 24, 20, 16 and 32. All eight explicit §8(b) cases are settled analytically. | The general corollary assumes the analytic classification. |
| §§10–11, normalizers and tables | **Proved** all 42 Table 1 modular orders and all 28 Table 2 normalizer indices on the stated groups. Full analytic orders are known in 17 of 42 rows, including [row 8](Paper60/Row30/Tower.lean), [row 11](Paper60/Row33/Classification.lean) and rows 36, 39, 40 and 41. The [refined Hurwitz bounds](Paper60/NearHurwitzWork/RefineHurwitz.lean) exclude orders 252 and 756 in rows 6 and 27 respectively. [Table 1](Paper60/AutomorphismTables.lean) · [Table 2](vendor/normalizer-lean/NormalizerDelta/Table2.lean) · [Remaining orders](notes/2026-12-12-section8-inventory.md) | Finish the 25 remaining full automorphism orders and compare with the geometric curves. The new general corollaries still use the stated classification hypotheses. |

The main [audit](Audit.lean) and [full gonality audit](companions/gonality/Audit.lean) have separate replay commands. The FLT comparison has its own [audit](companions/ogg-port/audit.py). [Build instructions](README.md#build-and-audit)

## First independent targets

1. **Restriction and conductor inputs.** `irreducible_on_open_subgroup_of_primitivePacket` reduces strong irreducibility to ordinary irreducibility and exclusion of continuous quadratic self-twists. Squarefree primitive forms of trivial nebentypus have no such self-twists, and their strong irreducibility follows from ordinary irreducibility. For trivial nebentypus and a Tate prime away from the primitive level, `irreducible_of_trivialPrimitivePacket_of_ribet` constructs the required integral adic model and matches the pinned Ribet theorem. The upstream Ribet replay and the conductor comparison for twists are the next inputs to Corollary 3.4. [Restriction criterion](companions/ogg-port/CheckPrimitiveIrreducibilityProjectiveTrace.lean) · [Squarefree restriction](companions/ogg-port/CheckSquarefreeTateRestriction.lean) · [Ribet reduction](companions/ogg-port/CheckPrimitiveIrreducibilityRibet.lean)
2. **Trace certificates.** Done: [`finalX0`](Paper60/SectionSeven/Brandt/Coverage.lean) is empty. The last four levels use Eichler orders (221, 247, 250) and the order of level 17² (289), with a Gauss-sum cusp criterion at composite level ([note](notes/2026-12-15-brandt-traces.md)). The [arithmetic formula](Paper60/SectionSeven/ResidualTraceFormula.lean) passes all 40 tests. A strict certificate at a divisor gives one at all multiples where its prime remains good.
3. **CM.** Use the [two local criteria](notes/2026-12-15-theta-ray.md). One ordinary split prime gives a primitive character. Equality of the levels still needs a bound for the repeated prime factors specified in [CheckRibetOrdinaryMatch](companions/ogg-port/CheckRibetOrdinaryMatch.lean).
4. **Small models.** The [level-30 proof](certificates/row30/README.md) finishes the explicit X₁ list. Test the canonical approach on other genus-five rows and pursue ordinary X₀ cases independently.
5. **Table 1.** Resolve the remaining candidate orders for rows 6, 10, 16, 17, 20, 27 and 37 in [NearHurwitzWork](Paper60/NearHurwitzWork).

The ready targets can be developed on distinct branches. Cross-project model and reduction work should be coordinated with the Ogg formalization. [Contributor instructions](AGENTS.md)

## Checkpoints on `codex/paper60-cusps-and-small-levels`

* [Central48.classification_24](Paper60/SectionEight/Central48Classification.lean)
  proves order 16 and modularity on the compact analytic X₁(24). The
  [two unramified double covers](Paper60/SectionEight/Central48QuarticGenus.lean)
  have nonisomorphic targets. The [deck centralizers](Paper60/SectionEight/Central48Pair.lean)
  and [Atkin–Lehner witnesses](Paper60/SectionEight/Central48Matrices.lean)
  give a self-normalizing modular subgroup. The [genus-five bounds](Paper60/SectionEight/Central48Bounds.lean)
  leave 16 or 48. In the latter case the [coset action](Paper60/SectionEight/Central48Group.lean)
  and [normal core](Paper60/SectionEight/Central48Core.lean) force a unique
  Sylow 3-subgroup. Its fixed points contradict the [Riemann–Hurwitz counts](Paper60/SectionEight/Central48Hurwitz.lean).
* [Yang37.reduction_to_fourier](Paper60/Yang37Picard.lean) reduces both
  analytic orders to the order of one actual Fourier-side divisor class.
  [Yang37.Descent.exists_pullback](Paper60/Yang37Descent.lean) works for
  every inclusion of diamond subgroups at positive level.
* [ResidualTraceFormula.strict_scaledSquareTrace](Paper60/SectionSeven/ResidualTraceFormula.lean)
  gives the strict inequality for the arithmetic expression at all 40 listed
  levels. The [Sage check](certificates/extra/verify_trace_formula.py) matches the
  list against the successive exclusions and verifies the traces by PARI cusp
  forms and by cuspidal modular symbols. The analytic conclusion
  `strictTrace_of_comparison` still assumes the trace formula for the actual
  operator. The subsequent [Brandt certificates](Paper60/SectionSeven/Brandt/Coverage.lean) settle all 40 levels independently.

### Remark 9.3 · Exact order on the compact analytic curve

[Two eta products](Paper60/Yang37Unit.lean) give [two principal relations](Paper60/Yang37Principal.lean)
on the compact analytic intermediate curve. Write P, Q, R for the points above
infinity labelled by 1, 2, 4. We have 21[Q−P] = 0 and [R−P] = 5[Q−P].
In particular the orders in Remark 9.3 divide 21. If 3 or 7 annihilates [Q−P],
the [five principal divisors](Paper60/Yang37Five.lean) give five functions
in L(7R) with distinct orders at P. This is impossible by [Riemann–Roch](Paper60/Yang37RiemannRoch.lean),
since the curve has genus four and dim L(7R) = 4. The [exact order](Paper60/Yang37Exact.lean)
then follows for both zero-cusp differences by Fricke and the diamond action.

## Level 22 classification

[Diamond22.classification_22](Paper60/SectionEight/DiamondClassification.lean) proves
that the compact analytic X₁(22) has exactly twenty automorphisms, all modular.
Exactly four automorphisms of X₀(22) lift. These are precisely its modular
automorphisms, and each has five lifts.

The [deck group](Paper60/SectionEight/DiamondDeck.lean) has order five.
[Descent](Paper60/SectionEight/DiamondNormalizer.lean) on its normalizer has exactly
this kernel. Every modular automorphism of the base has [five lifts](Paper60/SectionEight/DiamondModular.lean).
The Atkin–Lehner involution at 2 is [central with ten fixed points](Paper60/SectionEight/DiamondFixed.lean).
The [orbit bound](Paper60/SectionEight/DiamondOrbit.lean) and [Sylow argument](Paper60/SectionEight/Diamond120.lean)
prove normality. [Every automorphism descends](Paper60/SectionEight/Diamond22.lean).
The desired classification is equivalent to the descent image having order four.
[Excluding order three](Paper60/SectionEight/DiamondThree.lean) leaves 20, 40 and 80.
If eight divides the group order, a [cyclic stabilizer](Paper60/SectionEight/DiamondStabilizer.lean)
contains an element of order four squaring to the bielliptic involution.
[Riemann–Hurwitz](Paper60/SectionEight/DiamondFour.lean) gives four fixed points for
this element. The [free action of the diamonds](Paper60/SectionEight/DiamondAction.lean)
rules out this count. Only order twenty remains.

These results concern the compact complex curves. The comparison with curves
over the algebraic closure of ℚ remains open.

## Level 33 classification

[Paper60.table1_row11_genus_full_aut](Paper60/Row33/Classification.lean) proves genus five and full analytic order eight for the subgroup generated by −1 and 29. All automorphisms are modular. The [certificate guide](certificates/row33/README.md) describes the canonical net, the projective image and the kernel.

## Level 30 classification

[Row30.x1_classification](Paper60/Row30/Classification.lean) gives order 32 and modularity on the compact analytic X₁(30). [Table 1, row 8](Paper60/Row30/Tower.lean) gives genus five, order 16 and modularity for the intermediate subgroup generated by −1, 19 and 11. The proof uses the actual weight-two forms and their canonical quadrics on this curve. [Proof and replay](certificates/row30/README.md)

Every intermediate automorphism lifts twice. Exactly eight base automorphisms lift through the tower, each in four ways. [Row30.base_images and Row30.base_lifts](Paper60/Row30/Tower.lean) settle both descent conditions without computing the full automorphism group of X₀(30).

### Earlier group-theoretic bounds

These bounds record the alternatives before imposing the canonical equations. Only the pair (32, 16) survives the [classification](Paper60/Row30/Classification.lean).

**Descent is proved.** [Thirty.descent](Paper60/SectionEight/ThirtyDescent.lean)
shows that the centralizer of the upper deck involution is the whole group.
Every automorphism therefore descends to the genus-five curve of Table 1, row 8
(`Thirty.descends`), and `Nat.card G = 2 * Nat.card descend.range`. The
[sign argument](Paper60/SectionEight/ThirtySigns.lean) puts the square of the
order-eight generator in the normal core of the diamond normalizer. Its
conjugates with the same square are normalized by the generator, so they
commute with it. The free pair obstruction then excludes the index-three
centralizer at order 384. [Details and the GAP checks below](notes/2026-12-15-x1-30-descent.md)

**Group theory alone cannot finish.** By GAP, for each of the orders 64, 96,
128, 192 and 320 there is a genus-nine surface with a group of that order
whose subgroup isomorphic to the modular group acts with the same topological
type as on X₁(30). Excluding these cases requires information about X₁(30),
X₀(30) or the genus-five curve as particular curves. If 16 does not divide
the order of the automorphism group of X₀(30), then 64, 128, 192 and 320 are
excluded; order 96 needs a separate argument. The [degree-four cover](Paper60/SectionEight/DiamondCovers.lean)
is unramified, as are both [double covers through Table 1 row 8](Paper60/SectionEight/ThirtyCovers.lean).
The intermediate genus is five. The [Atkin–Lehner matrix at 2](Paper60/SectionEight/ThirtyMatrices.lean)
acts with order eight. Its square is a diamond of order four and Fricke
conjugates it to its inverse. The [fourth power](Paper60/SectionEight/ThirtyTower.lean)
generates the upper deck group. Every nonidentity power acts freely.
[Every automorphism descends](Paper60/SectionEight/ThirtyOdd.lean) to the
genus-five intermediate curve **if** the modular subgroup has odd index. The canonical argument settles both orders.

[Thirty.remaining_orders](Paper60/SectionEight/ThirtyOrders.lean) leaves
**32, 64, 96, 128, 192, 320 and 384** unconditionally. At odd modular
index only 32 and 96 remain. The [Hurwitz order 672](Paper60/SectionEight/ThirtyBounds.lean)
is impossible for any compact Riemann surface of genus nine.

At orders 160 and 288 the [branch orbit](Paper60/SectionEight/ThirtyBranch.lean)
of length 32 forces exactly sixteen Sylow subgroups at 5 and 3 respectively.
The central upper deck involution and [Burnside transfer](Paper60/SectionEight/ThirtyTransfer.lean)
would make the modular subgroup normal. Its squares generate the four
diamonds, so these would also be normal. Fricke interchanges the two
generators, giving a subgroup of index two. The [parity proof](Paper60/SectionEight/ThirtyParity.lean)
excludes such a subgroup because a quadratic cover of the genus-zero
base would be branched above at most one point.

[Thirty.classification_iff](Paper60/SectionEight/ThirtyReduction.lean)
reduces the full analytic classification to order 16 for the image of
descent on the genus-five curve. Order 16 for its full automorphism group
suffices. All [16 modular automorphisms](Paper60/SectionEight/ThirtyLifts.lean)
lift twice. The exact count rules out nonmodular lifts. If any automorphism
fails to descend, the normalizer of the cyclic order-four diamond group
has order divisible by 64. At modular index nine, parity and Sylow
conjugacy force the upper deck involution to be central.

For the [lower double cover](Paper60/SectionEight/ThirtyMiddle.lean), the
number of liftable automorphisms of X₀(30) is a multiple of eight. If
fewer than 16 lift, then the genus-five modular subgroup is self-normalizing
and the full middle group has order 16 or 48. Under the same hypothesis
every automorphism upstairs descends and the only possible orders upstairs
are 32 and 96. Order 96 would require all 48 middle automorphisms to lift.
This applies in particular if the full analytic group of X₀(30) has order
eight. The lower image has order eight. The [comparison of descent images](Paper60/SectionEight/ThirtyImages.lean)
gives two conditions, both now proved. Together they are equivalent to
order 32 and modularity on the compact analytic X₁(30).

* The number of automorphisms of X₀(30) lifting to X₁(30) is indivisible
  by 16. This is equivalent to odd modular index upstairs. The liftable
  group here is contained in the image for the lower double cover.
* The number of automorphisms of the genus-five curve lifting to X₁(30)
  differs from 48. At odd modular index, exactly 48 lift if the full group
  upstairs has order 96.

[Thirty.five_not_dvd_base](Paper60/SectionEight/ThirtyBase.lean) rules out
a factor of five in the full group of X₀(30). In genus three, divisibility
by eight leaves only 40 and 80 as candidates divisible by five. The
[Sylow count](Paper60/SectionEight/ThirtyGenusThree.lean) excludes 40 and
forces a quotient of order five at 80. The [prime-index obstruction](Paper60/SectionEight/ThirtyParity.lean)
excludes that quotient since only one branch index is divisible by five.
Consequently, if X₁(30) has 320 automorphisms, the normalizer of the
diamonds has order 64, its index is five and exactly 16 automorphisms
of X₀(30) lift to X₁(30). The [upper deck
involution](Paper60/SectionEight/Thirty320.lean) would be central. Its five
possible conjugates would otherwise generate a group of exponent two
whose order is at most eight by the Fricke relation. Conjugation by an
element of order five then acts trivially, a contradiction.
Thus order 320 forces the full middle group to have order 160, with every
automorphism lifting. Both descent images on X₀(30) coincide in this
case.

[Thirty.descent_alternatives](Paper60/SectionEight/ThirtySmallNormalizer.lean)
proves that **every automorphism descends to the genus-five curve unless
the group has order 384, the upper deck involution has three conjugates
and its centralizer has order 128**. In particular descent holds for all
six smaller candidates. The [genus-nine obstruction](Paper60/SectionEight/ThirtyFreePair.lean)
rules out two mutually normalizing cyclic groups of order four with all
three involutions acting freely. Their product of order 16 cannot act
freely by Riemann–Hurwitz. This proves descent at order 192. For orders
divisible by 128 the normalizer of an order-64 overgroup of the modular
subgroup forces 128 to divide the centralizer order as well. The [genus-five order
bound](Paper60/SectionEight/Central48Bounds.lean) now applies even when
the modular subgroup is not known to be self-normalizing. Normality of
this subgroup would make the lower deck involution central. Burnside
transfer and the Sylow counts therefore exclude orders 80, 144 and 336.
The triangle signature test also excludes 112, 128 and 176.

[Thirty.compatible_orders](Paper60/SectionEight/ThirtyMiddleOrders.lean)
gives the following necessary conditions. The last column counts
automorphisms of the intermediate curve that lift along the upper
double cover. Each has exactly two lifts.

| Order on X₁(30) | Possible full orders on the genus-five curve (Table 1, row 8) | Number lifting |
| ---: | --- | ---: |
| 32 | 16, 32, 48, 64, 96, 160, 192 | 16 |
| 64 | 32, 64, 96, 160, 192 | 32 |
| 96 | 48, 96, 192 | 48 |
| 128 | 64, 192 | 64 |
| 192 | 96, 192 | 96 |
| 320 | 160 | 160 |
| 384 | 192 | 192 |

The pair (32, 16) is proved. The table records earlier bounds only. The last row
uses [Thirty.descent](Paper60/SectionEight/ThirtyDescent.lean): at order 384
every automorphism descends, so 192 automorphisms of the genus-five curve lift.

[Thirty.six_conjugates](Paper60/SectionEight/ThirtySixConjugates.lean)
further shows that failure of descent requires six conjugate cyclic
groups of order four, two per upper deck involution. Exactly 16 base
automorphisms would lift all the way to X₁(30). With three conjugate
diamond groups, their generators would commute and the only nonidentity
squares in their normal closure would be the three free involutions.
This contradicts the free pair obstruction. The signs of the actions on the
three involutions and the six groups are controlled in
[ThirtySigns](Paper60/SectionEight/ThirtySigns.lean), which completes the
proof of descent.

[ThirtyFour.no_index_four and ThirtyFour.dependent](Paper60/SectionEight/ThirtyFour.lean)
exclude a normal subgroup of index four at order 384. For the signature
(2,3,8) the ramification indices in a degree-four Galois quotient divide
2, 1 and 4 respectively, too little ramification for Riemann–Hurwitz.
Thus the two sign characters cannot be independent. This is the input to
[ThirtySigns](Paper60/SectionEight/ThirtySigns.lean).
