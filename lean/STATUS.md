# Paper 60 theorem status

[Handoff](HANDOFF.md) · [Scan, CM bounds and N = 25](notes/2026-12-23-scan-followup.md) · [Marked moduli companion](notes/2026-12-22-moduli-integration.md) · [Lists, recount and joint replay](notes/2026-12-20-lists-integration.md) · [Theorem 1.1 and the corollaries](notes/2026-12-20-corollaries.md) · [Section 8 traces](notes/2026-12-20-complete-traces.md) · [Reference check against `71261d1`](notes/2026-12-20-reference-check.md) · [Order integration and estimate](notes/2026-12-17-order-integration.md) · [After-56 integration](notes/2026-12-16-after56-integration.md) · [Signed eta traces](notes/2026-12-16-signed-eta.md) · [Individual traces](notes/2026-12-16-individual-traces.md) · [Section 8 and the list of 210 pairs](notes/2026-12-16-section-eight-cm.md) · [Every signed subgroup above 200](notes/2026-12-16-all-large-levels.md) · [Earlier §8 counts and estimate](notes/2026-12-16-cm-scan.md) · [Proposition 4.1 and the §5 criterion](notes/2026-12-16-positive-adjoints.md) · [Conductor and intersections](notes/2026-12-16-conductor-intersections.md) · [Real twists](notes/2026-12-16-real-twists.md) · [Current tables](notes/2026-12-16-x0-42-56-integration.md) · [Previous estimate](notes/2026-12-16-bases-integration.md) · [Geometric proof map](notes/2026-12-15-geometric-hecke.md) · [Good reduction](notes/2026-12-15-specialization.md)

This page records the scope of the Lean development. **Proved** refers to the stated Lean result, with its documented model and scope. **Conditional** means that the proof still requires a named mathematical input. The final target is Theorem 1.1 over the algebraic closure of ℚ, together with the corollaries and the numbered supporting results in the working manuscript. Numbers refer to the manuscript revision `71261d1` (20 December 2026). [Main analytic target](Paper60/MainStatement.lean) · [Audit](Audit.lean)

**Theorem 1.1 and all five corollaries are proved** in the joint companion, on the compact analytic curves and on the arithmetic Fourier function fields over the algebraic closure of ℚ, with only the standard axioms (cold release replays of `3e6eb48`, 21 December, [record](notes/2026-12-20-lists-integration.md#cold-release-replay-of-3e6eb48), and of `f289768`, 24 December, [record](notes/2026-12-23-scan-followup.md#cold-release-replay-of-f289768)). Import [Paper60Corollaries](certificates/eighttrace/inert/Paper60Corollaries.lean): `Paper60.OggPort.Corollaries.classification : Paper60.AnalyticTheorem11`, `arithmetic ι`, `corollary12`, `corollary13`, `corollary34`, `corollary104` and `corollary106`. These are statements about the analytic curves and the Fourier models.

**On the marked moduli curves over ℚ** the same results are proved in the cold release replay of `f289768` (24 December; 7,330 standard axiom reports, and `leanchecker` replayed all 811 moduli modules; [record](notes/2026-12-23-scan-followup.md#cold-release-replay-of-f289768)). Import [Paper60Moduli](companions/moduli/Paper60Moduli.lean). `Weber.arithmetic_descent` gives, for every N and Δ ∋ −1, a smooth proper curve over ℚ whose geometric points away from j = ∞ are the marked pairs, compatibly with j, Galois, diamonds and the Hecke correspondences. `MarkedCurve.theorem11` gives Theorem 1.1 for every such curve, and `MarkedCurve.corollary12`, `corollary13`, `corollary104`, `corollary106` and `SectionThree.marked34` give the corollaries. Corollary 3.4 now uses the CM factor of the Jacobian (`CMComparison.geometric_cm_comparison`). The X₀(N) parts of Corollaries 1.2 and 10.4 are also proved with the forgetful morphism of curves.

| Area | Checked results | Work still open |
| --- | --- | --- |
| Theorem 1.1 | **Proved** [`classification : AnalyticTheorem11`](certificates/eighttrace/inert/CorollaryOrderInputs.lean) for every compact analytic curve of genus at least two, and `arithmetic ι` on the arithmetic Fourier fields over the algebraic closure of ℚ for every embedding ι, including genus 9 and the counts 96, 48 and 48 at the intermediate level 63. The proof applies `analyticTheorem11_of_empty_orders` to `Scan.remainingOrders_eq_nil`. | On the marked curves: `MarkedCurve.theorem11` (cold release replays of `f993d2f` and `f289768`, [record](notes/2026-12-23-scan-followup.md#cold-release-replay-of-f289768)). |
| Corollaries 1.2, 1.3, 10.4, 10.6 and Remark 9.2 | **Proved** on the Fourier fields as `corollary12` (with `genus_x1_fourier_iff`), `corollary13`, `corollary104`, `corollary106` and `remark92_fourier` ([map](notes/2026-12-20-corollaries.md)). `corollary13` is an equivalence, stronger than the printed statement. | On the marked curves: `MarkedCurve.corollary12`, `corollary13`, `corollary104`, `corollary106`. The X₀(N) parts of 1.2 and 10.4 also hold with the forgetful morphism of curves ([MFMarkedCorollaries](companions/moduli/MFMarkedCorollaries.lean)). |
| §9 | [All five exceptional pairs](companions/ogg-port/CheckFiveArithmetic.lean) have the stated orders and index two on the arithmetic Fourier fields over the algebraic closure of ℚ. [Proposition 9.1](companions/ogg-port/CheckProposition91.lean) gives the unramified double cover, central diamond, two lifts, quotient S₄ × C₂ and all counts. Modularity is defined via the normalizer after a chosen embedding in ℂ. | On the marked curves: `Forget.exists_proposition91` gives compatible models over ℚ with the finite étale double cover X_{Δ₆₃}(63) → X₀(63) (genera 9 and 5), the central diamond, exactly two lifts of each automorphism, the quotient S₄ × C₂ and the counts 96/48 and 48/24. |
| Remark 9.3, level 37 | **Proved** [order 21 in the Galois-fixed subgroup of the Fourier Jacobian](notes/2026-12-17-arithmetic-cusps.md) for the Fricke-labelled zero fibre. [Geometrically](companions/ogg-port/CheckArithmeticCusps37.lean) the order holds for either fibre. | On the marked curve: `RMRemark93Fricke.remark93_marked_cusps`, order 21 in Pic⁰ of the function field under the twisted Galois action (not Pic⁰ of the scheme). `RMRemark93.remark93_reduction`: order 21 modulo every prime ℓ ≠ 37 ([note](notes/2026-12-22-remaining-mathematics.md)). |
| §3, Galois and Hecke | [Lemma 3.1(a)](companions/ogg-port/CheckRealTwistRestriction.lean) for classically normalized primitive Tate blocks at p away from the first level. [Real self-twists are excluded](companions/ogg-port/CheckRealTwistExclusion.lean). [The self-twist count](companions/ogg-port/CheckPacketCMBasis.lean) equals the CM dimension, including old copies. [The character quotient](companions/ogg-port/CheckGeneralTateSplitting.lean) and [Frobenius intertwining](companions/ogg-port/CheckGaloisHecke.lean) hold on the actual Tate module. [Lemma 3.1(b)](companions/ogg-port/CheckConductorDescent.lean) gives conductor divisibility and the cyclotomic kernel inclusion for arbitrary weight-two newforms. | On the marked curve ([companion](companions/moduli/README.md)): 3.1(a) for any auxiliary prime (`Twist.lemma31a_twist`), 3.1(b) (`Twist.lemma31b`), 3.2 and 3.5 on the geometric Jacobian (`SectionThree.geometric32`, `geometric35`) and 3.3 for fixed abelian subvarieties (`Fixed.lemma33_geometric`). |
| Corollary 3.4 and Proposition 3.5 | [Descent, diamond conjugation and the Hecke identity](companions/ogg-port/CheckConductorDescent.lean) under the numerical CM inequality on the weight-two cusp space. These hold on the arithmetic Fourier field and analytic Picard group for every prescribed lift. The public form is `Corollaries.corollary34`. | Resolved on the marked curve: `SectionThree.corollary34` uses the geometric CM dimension (`CMComparison.geometric_cm_comparison`), and `SectionThree.marked34` gives the unique descent to X_Δ(N) ×_ℚ Spec K, independence of the lift and the diamond formula, with u^σ = σ ∘ u ∘ σ⁻¹ on geometric points (`SectionThree.conjugate_points`). |
| §4, correspondences | [Infinite intersection gives equality with multiplicities](companions/ogg-port/CheckCorrespondenceWeights.lean). [Finite intersection gives the trace formula](companions/ogg-port/CheckIntersectionSingle.lean) using local orders on the Hecke cover. [All three parts of Proposition 4.1](companions/ogg-port/CheckPositiveProposition.lean) hold for every arithmetic automorphism and every prescribed lift. [Part (b)](notes/2026-12-16-positive-adjoints.md) requires only the strict norm difference at a good prime. | On the marked curve: `Criterion.proposition41_statement` on geometric points and all divisors, for every lift, with the geometric CM dimension in (a) and (c). |
| §5, modularity criterion | [The combined criterion](companions/ogg-port/CheckPositiveCriterion.lean) proves arithmetic modularity under (a), (b) or (c) for arbitrary signed subgroups. The [strict trace comparison](companions/ogg-port/CheckIntersectionLevels.lean) is proved. [Hecke supports](companions/ogg-port/CheckHeckeCommonComponent.lean) recover both markings at every good prime. | The separate descending-isogeny and multiplicity lemmas are bypassed by this proof. On the marked curve: Lemmas 5.3 and 5.5 (`OneCorrespondence.lemma53`, `lemma55`), Lemma 5.4 (`Weighted.marked_birational`, `Weber.moduli_ramification`) and Theorem 5.6 (`Criterion.theorem56_marked`). Lemma 5.2 in every genus (`Forget.lemma52`). |
| §6, CM and numerical scans | **Proved** [Propositions 6.1 and 6.3](companions/ogg-port/CheckRibetComplete.lean) on the weight-two cusp spaces, including [exact newness for every conductor](Paper60/CMBridgeWork/ThetaExactLevel.lean), the [primitive character count](notes/2026-12-13-ribet-count.md), the upper bound and equality for the contribution at D > 4. The scans in [6.8](Paper60/FullScanWork/Full68.lean) and [6.9](Paper60/FullScanWork/Global69Bound.lean) are exhaustive. | `CMComparison.geometric_cm_comparison` gives the CM and non-CM factors of the Jacobian with the cusp-space dimensions. **Proposition 6.10** is proved exactly (`OggPort.Scan.Exact.proposition610`): among 1,842 proper signed subgroups at the 55 levels, 63 fail the strict character inequality, at 26 levels (46, 2 and 15 at indices 2, 3 and 4). |
| §7, levels above 200 | **Proved** [modularity for every signed subgroup](notes/2026-12-16-all-large-levels.md) on the analytic curve and arithmetic Fourier field. [The full order](companions/gonality/SectionSevenReduction.lean) equals the normalizer formula. | No large-level exclusions remain. The proof bypasses the manuscript’s exact count of failures of the earlier sufficient inequality. The §7 numbers (Proposition 7.1, Lemma 7.2, 2743, g(X₀(6912)) = 1081, the two subgroups at 4608, which are exactly the failures of the strict test of Proposition 6.10 there by `RMSec7.fails_4608_iff`) are `RMSec7.*` ([note](notes/2026-12-22-remaining-mathematics.md)). The CM bounds 236, 392 and 428 of l. 533 are proved as printed (`SFCM.cm_X0_6912_le_236`, `cm_4608_l533`, [note](notes/2026-12-23-scan-followup.md)). |
| §8, specialization | [Good models](companions/ogg-port/CheckGoodModels.lean), [injective specialization](companions/ogg-port/CheckGeometricSpecialization.lean), [Tate equivalences](companions/ogg-port/CheckReductionTate.lean) and [special-fibre faithfulness](companions/ogg-port/CheckSpecialTateFaithful.lean). [Frobenius squared](companions/ogg-port/CheckHecke127Special.lean) commutes for both level-63 curves at 127. | Other rows need their own Hecke input. A finite-field enumeration would still require an identified model and exhaustive count. |
| §8, Lemma 8.2 | **Proved** in general on the marked curves ([`Forget.lemma82`](companions/moduli/MFLemma82.lean)): for −1 ∈ Δ ⊊ Δ' with genus at least two downstairs, either hypothesis (a) (no geometric homomorphisms between the two factors) or (b) (index two and a small shared part, via primitive central idempotents) gives a normal deck group, unique descent of every automorphism and the modularity implication. Lemma 5.2 is `Forget.lemma52`. [record](notes/2026-12-22-moduli-integration.md) | Applications (supplementary): all twelve curves marked a) and b) in Table 1, with the paper's Δ′, descent and modularity ([`Lemma82.Summary`](companions/moduli/L82Summary.lean); N = 75 and 192 by `Summary.orders75` and `orders192` in [L82LastOrders](companions/moduli/L82LastOrders.lean), with X₀(192) of order 192 by `X0Aut.X0_192_full_aut`). |
| §8, levels 13–200 | **Complete.** [At least 1,377 of 1,449 eligible pairs](companions/gonality/SectionEightEisenResults.lean) satisfy both conclusions after the scan, the 82 separate order arguments and the Eisenstein step. The remaining [67 pairs on 27 levels](certificates/eightpairs/open-jobs.csv) are settled by `Scan.all_residual_traces` (41 traces) and the norm criterion at 23 for the order-12 subgroup at 144 ([traces](notes/2026-12-20-complete-traces.md)). `Scan.remainingOrders = []` (`remainingOrders_eq_nil`). | The [numerical scan](notes/2026-12-17-eisenstein.md) alone has 1,295 of the manuscript's 1,362. The manuscript's exact scan count is a separate claim from the classification. On 79 of the printed 87 curves the bounded scan of `xdelta.m` finds no witness (`SFScan.scan_fails_all`); 8 are not certified ([note](notes/2026-12-23-scan-followup.md)). |
| §8(a), ordinary X₀ curves | [All 37 genera and modular orders](Paper60/X0Batch/Section8a.lean) and [all 37 exact full orders](companions/ogg-port/CheckSectionEightOrdinary.lean) are certified (`fullIndices = {0, …, 36}`), including 37, 63 and 108 with twice the modular order. | None. |
| Corollary 1.2 and small models | **Proved** for the compact analytic curves [X₁(13), X₁(16), X₁(18)](Paper60/ClaudeWork/CorollaryX1Small.lean), [X₁(20)](Paper60/X20ModelWork/Classification.lean), [X₁(21)](Paper60/SectionEight/Central21.lean), [X₁(22)](Paper60/SectionEight/DiamondClassification.lean), [X₁(24)](Paper60/SectionEight/Central48Classification.lean) and [X₁(30)](Paper60/Row30/Classification.lean), with orders 12, 8, 12, 16, 24, 20, 16 and 32. Their [eight arithmetic orders and modularity](companions/ogg-port/CheckSectionEightCoverage.lean) are proved. The three §8 lists have exact orders for all 87 entries. The general Corollary 1.2 is `Corollaries.corollary12`. | On the marked curves: `MarkedCurve.corollary12`. |
| Full level, `rem:XM` | **Proved** the [full group and modularity for every M ≥ 7](notes/2026-12-15-full-level.md) on the compact analytic curve and the [arithmetic Fourier field](companions/ogg-port/CheckFullLevel.lean). The group is SL₂(ℤ/Mℤ) modulo the two signs. | The general classification outside this family remains open. |
| §§10–11, normalizers and tables | All 42 [Table 1](Paper60/AutomorphismTables.lean) modular orders and 28 [Table 2](vendor/normalizer-lean/NormalizerDelta/Table2.lean) normalizer indices are proved. [Table 1](companions/ogg-port/CheckTableOneGeometric.lean) has **all 42** exact orders (`provedRows = {0, …, 41}`). [Table 2](companions/moduli/RMTable2.lean) is **complete**: `RMTable2.table2` gives every column of all 28 rows, also on the marked curves, and `card_table2Curves` shows that these are all such curves with N ≤ 200 ([note](notes/2026-12-22-remaining-mathematics.md)). `corollary106` gives the order of every nonexceptional curve of genus at least two. The [bounds on the Fourier fields](companions/ogg-port/CheckOpusFourBounds.lean) are the exact orders for Table 1. Lean's Table 1 indices 34 and 35 are printed rows 35 and 34 ([below](#table-1-indices-and-printed-rows)). | Lemma 10.3 (`RMLemma103.lemma_10_3`) and the count 4397 of l. 796 (`RMCount400.result_400`) are proved. Remark 8.1 does not name the Klein quartic and Bring's curve. |

The main [audit](Audit.lean) and [full gonality audit](companions/gonality/Audit.lean) have separate replay commands. The FLT comparison has its own [audit](companions/ogg-port/audit.py). [Build instructions](README.md#build-and-audit)

## Open work

The first unconditional analytic and Fourier statements of Theorem 1.1 are complete. The following are separate from them.

1. **Marked moduli comparison (phase 2).** Proved in the cold release replay of `f289768` (24 December, [record](notes/2026-12-23-scan-followup.md#cold-release-replay-of-f289768)): the rational curve with its marked points, cusps, Galois action and Hecke correspondences, §3, Proposition 4.1, §5 and Theorem 1.1 with the corollaries on the marked curves. The forgetful morphisms X_Δ(N) → X_Δ'(N) over ℚ, Lemmas 5.2 and 8.2 and Propositions 6.10 and 9.1 followed (Codex's `Paper60-Maps`).
2. **Corollary 3.4.** Resolved on the marked curve (`SectionThree.corollary34`, `SectionThree.marked34`).
3. **Table 2.** Proved: `RMTable2.table2` for all 28 printed rows ([note](notes/2026-12-22-remaining-mathematics.md)).
4. **Manuscript statistics.** Proved: 1,449 curves and at least 1,362 satisfying Proposition 4.1 (§§7–8), the §7 numbers, the count 4397, Remark 8.3 at 128 and Remark 9.3 at every ℓ ≠ 37. Proved on 23 December: the CM bounds 236, 392 and 428, the example at N = 25, and the failure of the bounded search on 79 of the printed 87. Not certified: that failure on the other 8 ([note](notes/2026-12-23-scan-followup.md)).

Cross-project model and reduction work should be coordinated with the Ogg formalization. [Contributor instructions](AGENTS.md)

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

[The arithmetic comparison](notes/2026-12-17-arithmetic-cusps.md) transports the result to the Jacobian and proves rationality for the Fricke-labelled zero fibre. It also proves exact order 21 after reduction at 5, 11 and 13.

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

These analytic automorphism counts transfer to the arithmetic Fourier fields by [the finite-group comparison](companions/ogg-port/CheckFiniteAutComparison.lean).

## Table 1 at levels 32 and 40

The [level-32 proof](certificates/row32/README.md) and [level-40 proof](certificates/row40/README.md) give genus five, full analytic order 32 and modularity of every automorphism for the subgroups in rows 10 and 17 respectively. Level 32 uses fixed points, stabilizers and the center of the modular group. Level 40 uses five weight-two sections and the net of canonical quadrics. The [geometric comparison](companions/ogg-port/CheckTableOneGeometric.lean) gives these same counts on the Fourier fields.

[Row 16](companions/ogg-port/CheckRow16.lean) is the genus-nine curve of level 40 for Δ = ⟨−1, 21⟩. It has exactly 64 automorphisms, all modular, on both the compact analytic curve and its Fourier field over the algebraic closure of ℚ. [Vanishing of T₇](Paper60/Row40Hecke/MinusVanishing.lean) on the four-dimensional minus eigenspace supplies the last input to [Frobenius separation and descent](companions/ogg-port/CheckRow16Realization.lean).

## Table 1 indices and printed rows

Table 1 indices in Lean are zero-based positions in `NormalizerLean.Table1.entries` (`vendor/normalizer-lean/NormalizerDelta/Table1.lean`). They agree with the printed table (left column, then right column) except at 34 and 35, which are swapped. Lean index 34 is X_Δ(72) with Δ = ⟨±1, 47⟩ and 96 automorphisms, printed as zero-based row 35. Lean index 35 is Δ = ⟨±1, 47, 37⟩ with 192 automorphisms, printed as row 34. The data of every row agree with the manuscript. The vendored docstring's "printed order" is wrong only for these two rows, and the library is left unchanged. Below, "row" means the Lean index.

## Table 1 after the level 45, 48 and 72 proofs

The [combined theorem](companions/ogg-port/CheckTableOneGeometric.lean) proves the orders and Theorem 1.1 criterion for **all 42 indices**. The last eleven, 3–5, 9, 12, 19, 27, 29, 32, 37 and 38, were registered on 20 December ([lists integration](notes/2026-12-20-lists-integration.md)).

[Row 20](Paper60/Row45/Classification.lean) has order 48. [Rows 21–23](companions/ogg-port/CheckRows48.lean) have orders 32, 32 and 64. [Rows 33–34](companions/ogg-port/CheckRows72.lean) (printed rows 33 and 35) have orders 48 and 96. Every automorphism in these six rows is modular. The two ordinary bases [X₀(48) and X₀(72)](companions/ogg-port/CheckX0Bases.lean) have orders 48 and 96.

[Three degree-two maps](Paper60/X0Batch/README.md#table-1-covers-of-x₀n) are verified on the analytic curves and the [arithmetic Fourier fields](companions/ogg-port/CheckX0Covers.lean). Index 29 at level 60 has total ramification four. Indices 32 and 38 at levels 69 and 120 are unramified with two modular deck transformations each. The full groups of the three upper curves are now proved (row 29 from the base X₀(60), [row 32](notes/2026-12-20-x69.md), [row 38](notes/2026-12-20-x120.md)).

[Rows 15, 18, 28, 29 and 38](companions/ogg-port/CheckOpusFourHecke.lean) have central deck involutions and [unique geometric descent](companions/ogg-port/CheckOpusFourDescent.lean). [Row 15 now has order 8](companions/ogg-port/CheckTableOneGeometric.lean) using [the base of order 16](Paper60/OpusBases/Curve40.lean). The [bases at 42 and 56](notes/2026-12-16-x0-42-56-integration.md) give orders 16 and 32 at indices 18 and 28. Indices 29 and 38 now use the bases at 60 and 120. [Rows 4, 19 and 32](companions/ogg-port/CheckOpusFourRemaining.lean) are settled. The bases at 26 for rows 4 and 5 (`row4_of_hecke_tests`, `After56.table1_row5_of_normal`) are proved. The [two explicit level-28 models](Paper60/OpusBases/Genus4/All.lean) give orders 36 and 8 for rows 6 and 7.

The level-96 paragraphs below record the earlier analytic reduction. The order 64 of X₀(96) was then proved by the [level-96 grid certificate](certificates/grid96/README.md) (`X0Aut.X0_96_full_aut`, [integration](notes/2026-12-19-w2-integration.md)), which gives row 37 its order 128.

**The first level-96 reduction leaves 64, 192 and 320.** On the compact analytic curve the [stabilizer of infinity](Paper60/OpusBases/X96Inf.lean) has modular order four. Its orbit contains all sixteen cusps. A modular element of order four fixing an interior point would give an elliptic lift of squared trace two by [freeness of the projective action](Paper60/X0Aut/Elliptic96.lean). The [normalizer congruences](Paper60/X0Aut/Trace96.lean) exclude that trace. Thus normalizing the modular group preserves the cusps, so Lemma 5.1 (`lem:orbifold`) gives [self-normalization](Paper60/X0Aut/Cusps96.lean). Sylow's congruence excludes 128 and 384.

**One cusp suffices at level 96.** [`modular_of_cusp_image`](Paper60/X0Aut/Core96.lean) proves that an automorphism sending any cusp to a cusp is modular. For either remaining larger order, `core_card` gives an order-32 normal core. In degree five the [quotient obstruction](Paper60/SectionEight/ThirtyFour.lean) for signature (2,4,5) rules out permutation images of order 20 and 40. The translation by 1/4 is outside the core, since otherwise the entire group would preserve cusps. It therefore generates the modular group together with the core. The cyclic stabilizer of infinity centralizes the translation, so lies in the modular group by self-normalization. Transitivity gives the result at all cusps.

**At level 96 only 64 and 192 remain.** [The half translation fixes only cusps](Paper60/X0Aut/Exclude320.lean), so its entire centralizer is modular. In the larger cases the [Fricke and translation matrices](Paper60/X0Aut/Fricke96.lean) give commuting involutions independent modulo the centre if the core admits an automorphism of order five. Such an automorphism forces [a two-element centre and central squares](Paper60/X0Aut/Five32.lean). [Counting square roots of unity](Paper60/X0Aut/FiveCount.lean) gives 20, incompatible with two fixed elements modulo five. An element of order five in the full group would therefore centralize the core and in particular the half translation. This contradicts the modular order 64. The proof uses the compact analytic model.

**If the order is 192**, the quotient has [genus zero and signature (2,4,6)](Paper60/X0Aut/Signature96.lean). The stabilizer of infinity has order four, and the degree-two quotient coming from the coset action rules out (3,3,4) by Riemann–Hurwitz. An order-six automorphism fixes a noncusp and its cube belongs to the order-32 core. The grid certificate excludes this case.

**Row 37 is proved.** The [Tate comparison at 5](companions/ogg-port/CheckRow96.lean) needed only the [base bound](notes/2026-12-15-table1-integration.md#what-remains-at-level-96), now supplied by `X0Aut.X0_96_full_aut`. All 128 automorphisms upstairs are modular.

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
