# Paper 60 handoff for Codex and Claude Code

16 December 2026 · `codex/paper60-real-twists` · working manuscript `395e542`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. [All five positive cases](companions/ogg-port/CheckFiveArithmetic.lean) and [Proposition 9.1](companions/ogg-port/CheckProposition91.lean) hold on the Fourier fields over the algebraic closure of ℚ. The general exclusion is open. The comparison with a marked moduli model remains separate. Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a theorem.

## Start here

[Real quadratic self-twists, Lemma 3.1(a) and remaining effort](notes/2026-12-16-real-twists.md) extend `5a6a754f9829`. Import [CheckRealTwistRestriction](companions/ogg-port/CheckRealTwistRestriction.lean) for the restriction criterion and [CheckRealTwistCM](companions/ogg-port/CheckRealTwistCM.lean) for the unrestricted packet bound. Use `modular_above6912`, `modular_intermediate_above200` and `xOne_modular_above200` in the joint module. The [eleven pairs](notes/2026-12-16-real-twists.md#large-levels) concern index ≥ 2 outside the CM list.

[General proofs and the joint §7 application](notes/2026-12-16-hecke-geometry.md) extend `9210103`. Use [CheckAllLevelsCriterion](companions/ogg-port/CheckAllLevelsCriterion.lean) for the modularity tests and [CheckAllLevelsLifts](companions/ogg-port/CheckAllLevelsLifts.lean) for every lift. [SectionSevenModularity](companions/gonality/SectionSevenModularity.lean) proves exclusion at squarefree X₀ above 438 except 510 and 570, and at 69 more levels. Reuse [the exact count for all self-twists](companions/ogg-port/CheckPacketCMBasis.lean) and [the classical CM and non-CM sums](companions/ogg-port/CheckClassicalCMTrace.lean). Keep the ordinary base and cover queue with the separate Opus shift.

[The 16 December integration](notes/2026-12-16-opus-integration.md) combines Opus through `517da48` with the general comparison proofs at `d59c4a8`. The [order lists for all 70 entries](companions/ogg-port/CheckOpusFourBounds.lean) give 26 exact Table 1 orders and 10 exact Table 2 orders. [X₀(128)](Paper60/OpusFour/X128Full.lean) has order 128. [The Fourier-field theorem](companions/ogg-port/CheckOpusFourOrders.lean) also gives the two new Table 2 orders at levels 98 and 162.

[General arguments in §§3–5](notes/2026-12-16-general-galois.md) build on `4af5973`. Reuse [the gonality criterion](companions/ogg-port/CheckClassicalGonality.lean), [the squarefree X₀ theorem](companions/ogg-port/CheckSquarefreeGonality.lean) and [the two trace reductions](companions/ogg-port/CheckTraceModularity.lean). For the exclusion theorem one actual Frobenius lift suffices. For the full descent statement see [the all-lift criterion](companions/ogg-port/CheckGeneralDescent.lean).

The nine Opus commits after `890c620` through `1d47115` are integrated. [Section 8(a)](Paper60/X0Batch/README.md) has all 37 genera and modular subgroup orders, and full orders 96 at level 64 and 288 at level 144. Use [the Fourier-field results](companions/ogg-port/CheckX0Bases.lean) for the corresponding arithmetic statements.

[Five upper curves](companions/ogg-port/CheckOpusFourHecke.lean) now have unconditional analytic descent and [unique Fourier-field restriction](companions/ogg-port/CheckOpusFourDescent.lean). Prove modularity on the bases at 40, 42, 56, 60 and 120 for rows 15, 18, 28, 29 and 38 respectively. Reuse [the four other reductions](companions/ogg-port/CheckOpusFourRemaining.lean) when the cusp-space relations at 26, 28, 44 and 69 are proved. The three recent [cover calculations](companions/ogg-port/CheckX0Covers.lean) remain available.

[Six more Table 1 groups and the remaining level-96 bound](notes/2026-12-15-table1-integration.md)

The preceding integration `890c620` merged the 14 Opus commits through `7d17f26` into `5226ff2`. [The general comparison](companions/ogg-port/CheckDiamondRealization.lean) supplies the six Tate realizations. It completes [rows 21–23](companions/ogg-port/CheckRows48.lean) and [rows 33–34](companions/ogg-port/CheckRows72.lean). [Row 20](Paper60/Row45/Classification.lean) is unconditional by the canonical net. The [X₀ bases at 48 and 72](companions/ogg-port/CheckX0Bases.lean) are certified separately.

[Full-level curves X(M) for every M ≥ 7 and the first eight full Table 2 orders](notes/2026-12-15-full-level.md). Start with [the integral action](Paper60/FullLevel/Principal.lean) and [the arithmetic classification](companions/ogg-port/CheckFullLevel.lean). This adds five individual full orders beyond the three overlapping Table 1 cases.

The earlier integration `e8ede3c` includes the seven Opus commits after `2eff455` through `b9d235d` and the level-40 vanishing proof `3a77ed1`. The [proof map](notes/2026-12-15-geometric-hecke.md) includes the [previous estimate](notes/2026-12-15-geometric-hecke.md#planning-estimate).

* [Geometric comparison](companions/ogg-port/CheckLevel63HeckeComparison.lean) identifies the two automorphism groups in genus at least two by inverse pullback. [All 26 settled full orders](companions/ogg-port/CheckTableOneGeometric.lean) transfer to the arithmetic fields.
* [Frobenius squared at 127](companions/ogg-port/CheckHecke127Special.lean) commutes on functions and on Pic⁰ for both level-63 fibres. [Row 16 at level 40](companions/ogg-port/CheckRow16.lean) has genus 9 and all 64 automorphisms are modular. [The minus-space theorem](Paper60/Row40Hecke/MinusVanishing.lean) completes the Frobenius argument at 7.

* [Good models](companions/ogg-port/CheckGoodModels.lean) and [integral points](companions/ogg-port/CheckGoodModelsAction.lean). One smooth proper model and a compatible abelian scheme work at every prime away from the level.
* [Specialization](companions/ogg-port/CheckGeometricSpecialization.lean) embeds geometric automorphism groups in genus at least two. [Picard faithfulness](companions/ogg-port/CheckSpecialPicardFaithful.lean) and [finite-field descent](companions/ogg-port/CheckSpecialFrobeniusDescent.lean) isolate the remaining Frobenius and finite enumeration inputs.
* [Two-form rigidity](companions/ogg-port/CheckTwoFormTwistRigidity.lean) and [Section 3](companions/ogg-port/CheckTwoFormTwistSectionThree.lean). The primitive quadratic conductor problem is closed for squarefree X₀. Corollary 3.4 on the arithmetic Fourier field and both analytic Picard versions of Proposition 3.5 are proved for this family.

* [Ribet irreducibility](notes/2026-12-15-ribet-irreducibility.md). The good-prime theorem for trivial nebentypus gives strong irreducibility of every primitive constituent of squarefree X₀.
* [Level 32](certificates/row32/README.md) and [level 40](certificates/row40/README.md). Rows 10 and 17 have genus five and full analytic order 32, all modular. The running total is [26 of 42](STATUS.md#table-1-at-levels-32-and-40).

* [CM newforms](notes/2026-12-15-ordinary.md). Propositions 6.1 and 6.3 are proved in the [FLT companion](companions/ogg-port/CheckRibetComplete.lean). The main project independently proves [exact newness](Paper60/CMBridgeWork/ThetaExactLevel.lean) for all primitive characters, including nonsquarefree levels.
* [Level 33](certificates/row33/README.md). Table 1, zero-based row 11, has genus five and exactly eight analytic automorphisms, all modular.
* [Section 7](companions/gonality/SectionSeven.lean) gives the strict gonality or trace alternative for every subgroup containing −1 above level 200. The independent FLT companion now proves the general cusp-space CM inequality there outside the 58 exceptions of Proposition 6.9. The 40 trace certificates and the 58 exceptions are different lists.
* [Level 30](certificates/row30/README.md) at `af23db6` gives all 16 automorphisms of the genus-five intermediate curve and all 32 on X₁(30). Both groups are entirely modular. The two descent images on X₀(30) coincide and have order eight. The earlier [group-theoretic analysis](notes/2026-12-15-x1-30-descent.md) explains why the intermediate curve's canonical system was useful. All eight explicit X₁ cases in §8(b) are now settled analytically.

Use a checkout containing this branch. From its root, verify the integrated tip and the focused results before starting a fresh topic.

```bash
git log -1 --oneline
git status --short --branch
cd lean
lake build Paper60.Row45.Classification Paper60.X0Aut.Level96 Paper60.Row96Hecke.Assembly
{
  echo 'import Paper60.Row45.Classification'
  echo 'import Paper60.X0Aut.Level96'
  echo 'import Paper60.Row96Hecke.Assembly'
  grep -E '^#print axioms Paper60\.(table1_row20_genus_full_aut|Row45\.field_bound|X0Aut\.L96\.|Row96Hecke\.)' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

Check for newer work and create a fresh topic branch from the latest integrated tip. Coordinate ownership before starting. The [build instructions](README.md#build-and-audit) describe the optional Mathlib cache and separate companion replays. Use the pinned Lean 4.37.0-rc1, Mathlib `31ce06eaadf4` and Tau Ceti `0f7badd622bd`. Use the Najman Lean skill when available. The project instructions here also work without that skill.

After the [FLT replay](companions/ogg-port/README.md#replay), inspect `CheckProposition91`, `CheckFiveArithmetic`, `CheckTableOneGeometric`, `CheckHecke127Special`, `CheckRow16Realization`, `CheckRow16`, `CheckFullLevel`, `CheckDiamondRealization`, `CheckRows48`, `CheckRows72`, `CheckX0Bases`, `CheckX0Covers` and `CheckRow96` in the companion audit logs. The [tested import list](notes/2026-12-15-ordinary.md#combining-imports) records a name conflict between FLT and the full Tau Ceti elliptic-curve imports. Use focused imports for this comparison.

## Suggested first assignment for a new agent

Prove **|Aut X₀(96)| < 128** on the compact curve or on its Fourier field. The [base calculation](Paper60/X0Aut/Level96.lean) leaves 64, 128, 192, 320 and 384. Excluding the last four gives the exact order 64, and [the transfer to row 37](companions/ogg-port/CheckRow96.lean) gives 128 upstairs. The Frobenius argument at 5 is complete. Check for newer work before starting and use a separate file for the bound.

For an independent target, see the [16 remaining indices](notes/2026-12-15-table1-integration.md#what-changed) or extend the primitive-block comparison to nontrivial nebentypus. At levels 28 and 54 [the refined Hurwitz bounds](Paper60/NearHurwitzWork/RefineHurwitz.lean) already exclude the largest candidate orders.

## Independent work in priority order

| Assignment | First deliverable | Where to work |
|---|---|---|
| **CM comparison** | Apply the checked coefficients and dimensions to the remaining §8 cases. Coordinate the identification with the Jacobian before starting that comparison. | [Proposition 6.3](companions/ogg-port/CheckRibetComplete.lean) and [proof map](notes/2026-12-15-ordinary.md) |
| **Large levels** | The point-count branch is complete outside the 58 levels. Supply the strict trace intersection comparison for the other branch. | [Joint theorem](companions/gonality/SectionSevenModularity.lean) and [ranges](notes/2026-12-16-real-twists.md#large-levels) |
| **Galois and geometric comparisons** | [Lemma 3.1(a)](companions/ogg-port/CheckRealTwistRestriction.lean) and the sign question are settled. Establish the finite-intersection trace formula and compatible Hermitian adjoints. Prove Lemma 3.1(b) for the every-lift argument. | [Next proofs](notes/2026-12-16-real-twists.md#next-independent-proofs) and [status](STATUS.md) |
| **Further small levels and assembly** | Resolve ordinary X₀ cases, 16 Table 1 orders and 18 Table 2 orders. Connect the numerical alternatives to the geometric theorem and audit the corollaries. | [Inventory](notes/2026-12-12-section8-inventory.md) and [current refinements](STATUS.md) |

Keep the 40 trace-or-gonality cases separate from the 58 exceptions to the CM estimate. The 979 of 1,449 checked §8 numerical alternatives and the manuscript's 1,362 full criteria also measure different statements. Coordinate any further shared model and Jacobian comparisons with the Ogg team.

## Remaining effort

The [16 December revision](notes/2026-12-16-opus-integration.md#planning-estimate) is **$505–605 before Ogg** and **$680–840 including Ogg**. The previous checkpoint was $915–1,045, with an interim forecast of $820–960. These are estimates on the historical API scale.

## Verification and handback

* The [focused Lake build](notes/2026-12-16-opus-integration.md#verification), full `Paper60.lean` import and [main audit](Audit.lean) passed **2,076** axiom checks, including 238 additional endpoints. The replay used cached dependencies including the large Section 6 scans. Earlier builds of the entire dependency tree saw memory pressure in `GenusEnumeration.Result`.
* The [full gonality companion](companions/gonality/README.md#reusing-the-proofs) previously passed **135** reports against Paper 63 at `d545bab`. The [FLT companion](companions/ogg-port/README.md#replay) passed **964** reports across 231 modules after [integration](notes/2026-12-16-opus-integration.md#verification). The 6,749 FLT dependency sources were checked against a fresh preparation at the previous checkpoint. This replay reused those dependency objects.
* [Earlier verification records](https://github.com/F-Najman/automorphisms_XDelta/blob/8597542e35704c793c98ea96c081711aded9df22/lean/HANDOFF.md#verification-and-handback) include the focused Brandt builds, sign arguments, and previous branch replays.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
