# Paper 60 theorem status

[Agent handoff and priorities](HANDOFF.md) · [Remaining work and cost estimates](notes/2026-12-13-costs.md)

This page records the scope of the Lean development. **Proved** refers to the stated Lean result, with its documented model and scope. **Conditional** means that the proof still requires a named mathematical input. The final target is Theorem 1.1 over the algebraic closure of ℚ, together with the corollaries and the numbered supporting results in the working manuscript. [Main analytic target](Paper60/MainStatement.lean) · [Audit](Audit.lean)

| Area | Checked results | Work still open |
| --- | --- | --- |
| Theorem 1.1 and §9 | Nonmodular automorphisms exist on all five exceptional compact analytic curves. The modular subgroup has index two in each case. At the intermediate level 63, the genus is 9, the orders are 96 and 48, and the quotient by the central diamond is isomorphic to S₄ × C₂. [Five cases](Paper60/ExceptionalPositiveWork/Five.lean) · [Index two](Paper60/NextCountsWork/FiveCounts.lean) · [Proposition 9.1](Paper60/Level63Proposition91.lean) | Prove the exclusion for every other curve and transport the complete classification to the geometric model. |
| Remark 9.3, level 37 | **Proved in the explicit lattice quotient.** Both signed orbit differences have exact order 21. The orbit sizes and modular-unit parity checks are proved for Δ₃₇ = ⟨8⟩. [Yang37](Paper60/Yang37.lean) | Match the geometric cusp pullbacks with the Yang coordinates and descend the units or prove injectivity. The order on the intermediate Jacobian remains open. [Proof plan](notes/2026-12-13-ogg-reuse.md) |
| §§3–4, Galois and Hecke | Actual primitive rank-two Tate quotients have the paper’s Frobenius polynomial, determinant and good-prime unramifiedness. Each oldform block is a Galois-equivariant sum of the expected number of copies when the primitive block is irreducible. The geometric degeneracy maps give exact copies for squarefree coprime level ratios and decompose the entire Tate module at squarefree ambient level. Both twist directions in Lemma 3.1(a) and the cyclotomic factorization of finite-order characters are checked under the stated irreducibility hypotheses. [Primitive quotient](companions/ogg-port/CheckPrimitiveNewformRepresentationConjugate.lean) · [Oldform copies](companions/ogg-port/CheckGoodFrobeniusDensity.lean) · [Squarefree decomposition](companions/ogg-port/CheckSquarefreeFullTateDecomposition.lean) · [Twist equivalence](companions/ogg-port/CheckPrimitiveDirichletTwistConverse.lean) | Supply ordinary irreducibility of the primitive blocks, exclude nontrivial self-twists in the general non-CM family and prove the twist conductor bound on the actual representations. |
| Corollary 3.4 and Proposition 3.5 | **Conditional.** On the stated Fourier model the cyclotomic descent and diamond conjugation checks use `NonCMJacobianRealization`. The exact arithmetic Tate rank is twice the analytic genus. Rank-nullity now derives the non-CM multiplicity from the dimension of a surjective CM quotient. At squarefree level on the full diamond quotient, the actual all-non-CM realization is assembled from the geometric coordinates under the explicit Ribet and twist conductor inputs. The marked Picard identity uses the resulting data and the checked Hecke normalization. [Input structure](companions/ogg-port/CheckCorollary34.lean) · [Exact Tate rank](companions/ogg-port/CheckArithmeticTateGenusRank.lean) · [Squarefree realization](companions/ogg-port/CheckSquarefreeNonCMRealization.lean) · [Assembly](companions/ogg-port/CheckSectionThreeCMRank.lean) | Discharge the representation and CM inputs. Finish the global comparisons for the geometric marked curve, correspondences, and Proposition 4.1. |
| §5, modularity criterion | **Proved** for the marked orbifold equivalence. The non-CM kernel comparison and the Hecke-chain arithmetic have checked endpoints. [Marked equivalence](Paper60/CMScanWork/MarkedIff.lean) · [Chain arithmetic](Paper60/IndependentWork/HeckeChainsArithmetic/Result.lean) | Prove the CM isogeny argument, transport the chain multiplicities and show preservation of the cusps and elliptic markings from the geometric correspondence criteria. |
| §6, CM and numerical scans | **Proved** the primitive [character count](notes/2026-12-13-ribet-count.md), exact for D > 4 and an upper bound for D = 3, 4. The [theta sum](Paper60/CMBridgeWork/ThetaForwardSeries.lean) converges and is holomorphic. For actual CM newforms, the [Tate character](companions/ogg-port/CheckRibetTate.lean) exists and [D divides 4N](companions/ogg-port/CheckRibetInertia.lean). The finite numerical scans in [6.8](Paper60/FullScanWork/Full68.lean) and [6.9](Paper60/FullScanWork/Global69Bound.lean) are exhaustive. | The [global Proposition 6.1](Paper60/CMBridgeWork/ThetaForwardCusps.lean) is equivalent to `ThetaTransformationLaw` and `RibetModulus`. For the upper bound in Proposition 6.3, the second alone suffices. Prove the general [ray identity and conductor bound](companions/ogg-port/CheckRibetRay.lean). The Jacobian comparison remains separate. |
| §7, levels above 200 | **Proved** the strict trace or complex gonality inequality for every proper signed subgroup and all full diamond quotients outside [40 levels](Paper60/SectionSeven/ExtraCoverage.lean) between 201 and 438. [25 more certificates](certificates/extra/README.md) supplement the preceding 42. The cusp-space CM inequality holds for [squarefree X₀](Paper60/SectionSeven/CM.lean) and [all intermediate subgroups when every prime factor is 1 modulo 4](companions/ogg-port/CheckRibetVanishing.lean). | Prove a criterion for the remaining X₀ levels. The [general CM inequality](Paper60/SectionSeven/Ribet.lean) outside the 58 exceptional levels still needs the good-prime converse with a modulus bound. Link these estimates to the correspondence identity. |
| §8, levels 13–200 | Of the 1,449 signed subgroups of genus at least two, exactly 978 pass the point-count estimate. At least 979 satisfy the strict gonality or trace inequality including the trace at 105. [Subgroup count](Paper60/SectionEight/PointCount.lean) · [Geometric statement](companions/gonality/SectionEight.lean) | The paper counts 1,362 curves satisfying a full criterion. Its count includes CM and other branches. These two counts measure different things. |
| Corollary 1.2 and small models | **Proved** for the compact analytic curves [X₁(13), X₁(16), X₁(18)](Paper60/ClaudeWork/CorollaryX1Small.lean), [X₁(20)](Paper60/X20ModelWork/Classification.lean) and [X₁(21)](Paper60/SectionEight/Central21.lean), with orders 12, 8, 12, 16 and 24. At X₁(24) the full group has [order 16 or 48](Paper60/SectionEight/Central80.lean), and the modular subgroup of order 16 is self-normalizing. | Exclude order 48 at 24. Complete the classifications at 22 and 30, using the [checked covers](Paper60/SectionEight/X1Covers.lean) of degrees 5 and 4. The general corollary assumes the analytic classification. |
| §§10–11, normalizers and tables | **Proved** all 42 Table 1 modular orders and all 28 Table 2 normalizer indices on the stated groups. Claude's work also proves full analytic orders for zero-based rows 36, 39, 40 and 41. The [refined Hurwitz bounds](Paper60/NearHurwitzWork/RefineHurwitz.lean) exclude orders 252 and 756 in rows 6 and 27 respectively. [Table 1](Paper60/AutomorphismTables.lean) · [Table 2](vendor/normalizer-lean/NormalizerDelta/Table2.lean) · [Remaining orders](notes/2026-12-12-section8-inventory.md) | Finish the full automorphism orders and compare with the geometric curves. The new general corollaries still use the stated classification hypotheses. |

The main [audit](Audit.lean) and [full gonality audit](companions/gonality/Audit.lean) have separate replay commands. The FLT comparison has its own [audit](companions/ogg-port/audit.py). [Build instructions](README.md#build-and-audit)

## First independent targets

1. **Restriction and conductor inputs.** `irreducible_on_open_subgroup_of_primitivePacket` reduces strong irreducibility to ordinary irreducibility and exclusion of continuous quadratic self-twists. Squarefree primitive forms of trivial nebentypus have no such self-twists, and their strong irreducibility follows from ordinary irreducibility. For trivial nebentypus and a Tate prime away from the primitive level, `irreducible_of_trivialPrimitivePacket_of_ribet` constructs the required integral adic model and matches the pinned Ribet theorem. The upstream Ribet replay and the conductor comparison for twists are the next inputs to Corollary 3.4. [Restriction criterion](companions/ogg-port/CheckPrimitiveIrreducibilityProjectiveTrace.lean) · [Squarefree restriction](companions/ogg-port/CheckSquarefreeTateRestriction.lean) · [Ribet reduction](companions/ogg-port/CheckPrimitiveIrreducibilityRibet.lean)
2. **Trace certificates.** Start with [`outstandingX0`](Paper60/SectionSeven/ExtraCoverage.lean) and [the new generators](certificates/extra/README.md). A strict certificate at a divisor gives one at all multiples where its prime remains good.
3. **CM.** Use the [new proof map](notes/2026-12-13-cm-restriction.md). The slash transformation of the ideal sum and the principal-ideal identity with a conductor bound are independent. The upper bound only needs the second.
4. **Small models.** Finish X₁(24) by ruling out order 48. A [suggested argument](notes/2026-12-13-cm-restriction.md#section-8) uses the action on the three cosets of the modular subgroup. At 22 and 30 the checked extension degrees over X₀ are 5 and 4.
5. **Table 1.** Resolve the remaining candidate orders for rows 6, 10, 16, 17, 20, 27 and 37 in [NearHurwitzWork](Paper60/NearHurwitzWork).

The ready targets can be developed on distinct branches. Cross-project model and reduction work should be coordinated with the Ogg formalization. [Contributor instructions](AGENTS.md)

## Work in progress on `codex/paper60-cusps-and-small-levels`

This branch starts at the integrated handoff `47bb097`. The current assignments are

* Remark 9.3 — identify the marked cusp fibres of the degree-six map from X₁(37)
  and use the two elliptic stabilizers to descend principal divisors supported on cusps.
  The comparison with the Ogg presentation is a separate step.
* Section 8 — analyze the action on the three cosets of the modular subgroup of
  X₁(24) under the remaining order-48 hypothesis.
* Section 7 — test additional divisor-level trace certificates for the residual
  X₀ list, checking the prime and strict inequality at each target.

[Central48.coset_action](Paper60/SectionEight/Central48Group.lean) proves that a
self-normalizing subgroup of order 16 in a group of order 48 acts as a point
stabilizer in the full three-letter coset action of the ambient group. The
kernel has order eight. The exclusion of order 48 remains open.

[Central48.unique_three_of_noncommuting](Paper60/SectionEight/Central48Core.lean)
reduces the order-48 case to a unique Sylow 3-subgroup given two nonconjugate
elements with centralizer M and noncommuting a, b in M for which a, b, ab avoid
both conjugacy classes. The applications to the two deck involutions and to
fixed points on the curve still need verification.

[Yang37.Descent.exists_pullback](Paper60/Yang37Descent.lean) proves descent
of invariant meromorphic functions for every inclusion of diamond subgroups at
positive level. The same module proves `invariant_of_fixed` by evaluating the
constant quotient at a fixed point and `class_zero_of_invariant` for the
resulting principal divisor. The next step is to supply the fixed points and
generation argument for Δ₃₇.

[ResidualTraceFormula.strict_scaledSquareTrace](Paper60/SectionSeven/ResidualTraceFormula.lean)
proves the strict inequality for the arithmetic expression at all 40 listed
levels. The [Sage check](certificates/extra/verify_trace_formula.py) matches the
list against the successive exclusions and verifies the traces by PARI cusp
forms and by cuspidal modular symbols. The analytic conclusion
`strictTrace_of_comparison` still assumes the trace formula for the actual
operator. All 40 levels remain on the unconditional list.

[Yang37.pullback_coordinates](Paper60/Yang37Fibre.lean) identifies both
marked differences with the signed Yang vectors after pulling back and
evaluating the retained rows. Each marked fibre has six distinct points,
all with multiplicity one, for both [cusp families](Paper60/Yang37FibreLabels.lean).
The computed order 21 concerns the lattice quotient of these coordinates.

[Central48.exclude_of_fixed_counts](Paper60/SectionEight/Central48Action.lean)
now excludes order 48 for finite actions with the specified modular elements,
two free involutions and fixed-point counts. Applying this to X₁(24) requires
the geometric counts and matrix witnesses.

[Yang37.Descent.cuspidal_order](Paper60/Yang37Inertia.lean) proves that
pullback from XΔ₃₇ to X₁(37) preserves the order of every complex analytic
divisor class represented by a cusp divisor. The two elliptic matrices
supply the fixed points and generate the deck action modulo Γ₁.
[fricke_pullback_coordinates](Paper60/Yang37FibreFricke.lean) verifies the
zero-to-infinity marking on the actual divisor pullbacks. The remaining
order-21 comparison concerns principal divisors upstairs.

[Yang37.reduction_to_fourier](Paper60/Yang37Picard.lean) reduces both analytic
orders to the order of one actual Fourier-side divisor class. The conditional
`order_of_principal_comparison` needs the comparison with the lattice only
for multiples 3, 7 and 21 of that divisor. The diamond, Fricke and injectivity
steps in this reduction are unconditional.

[Central48.exclude](Paper60/SectionEight/Central48Hurwitz.lean) proves the
genus-five exclusion from two free nonconjugate involutions and the modular
witnesses, including all Riemann–Hurwitz counts. The [witnesses at level 24](Paper60/SectionEight/Central48Matrices.lean)
are checked on X₁(24). Integration with the two degree-two quotients is in progress.

[Yang37.downstairs_fibre](Paper60/Yang37FibreMarked.lean) checks that the
three distinct marked points exhaust each standard cusp fibre over X₀(37).
[remark93_of_principal_comparison](Paper60/Yang37Picard.lean) now quantifies
over every nonbase point above zero. Its remaining hypothesis is precisely
`PrincipalComparison`.
