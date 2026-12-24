# Paper 60 handoff for Codex and Claude Code

24 December 2026 · the release `lean-2026-12-24` on `main` (`claude/paper60-integrate-w5`) · manuscript `71261d1`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. **Theorem 1.1 and all five corollaries are now proved** on the compact analytic curves and on the arithmetic Fourier function fields over the algebraic closure of ℚ. The same results now hold on the marked moduli curves over ℚ, in the [moduli companion](companions/moduli/README.md) (cold release replay of `f993d2f`, 23 December). Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a task.

## Start here

**24 December 2026 (Claude).** The [cold release replay of `f289768`](notes/2026-12-23-scan-followup.md#cold-release-replay-of-f289768) passed: fresh clones, 20 h 19 min, every step rc 0, 7,330 standard axiom reports in the joint stage, and `leanchecker -v` replayed the eight certificate modules and all 811 moduli modules. The release is on `main` with the tag `lean-2026-12-24`. It contains the two revisions below.

**23 December 2026 (Claude), scan follow-up.** `claude/paper60-integrate-w5` adds 394 `SF*` modules to `companions/moduli` on top of w4 ([record](notes/2026-12-23-scan-followup.md)): on 79 of the 87 printed curves of §8 the bounded scan of `xdelta.m` finds no witness (`SFScan.scan_fails_all`), the CM bounds 236, 392 and 428 of §7 (`SFCM.cm_X0_6912_le_236`, `cm_4608_l533`), and the trace example at N = 25 (`SFTrace25.trace_example_25`). The modules are the package's, unchanged. The incremental joint replay verified 7,330 standard axiom reports, 251 of them in `SFEndpoints`, and `leanchecker -v` passed on all 394 modules and `Paper60Moduli`. Released as `lean-2026-12-24` (above).

**23 December 2026 (Claude), w4.** `claude/paper60-integrate-w4` adds 49 `RM*` modules to `companions/moduli` ([record](notes/2026-12-22-remaining-mathematics.md)): Table 2 (`RMTable2.table2`), Lemma 10.3 for every h, the count 4397, the scan statistics of §§7–8, the §7 numbers including the two failures at 4608 (`RMSec7.fails_4608_iff`, on Codex's public census in `PDLevel4608`), and Remarks 8.1, 8.3 and 9.3. The incremental joint replay verified 6,803 standard axiom reports, and `leanchecker -v` passed on every new and rebuilt module. Its cold replay was stopped on 23 December, after its `verify` step had passed, in favour of the cold replay of w5, which contains w4 and passed (above).

**23 December 2026 (Claude).** The [cold release replay of `f993d2f`](notes/2026-12-22-moduli-integration.md#cold-release-replay-of-f993d2f) passed: fresh clones, 16 h 0 min, every step rc 0, 6,493 standard axiom reports in the joint stage, and `leanchecker -v` replayed the eight certificate modules and all 368 moduli modules. The release is on `main` with the tag `lean-2026-12-23`, under the Apache 2.0 licence. The next revision is described above; it is not part of this release.

**22 December 2026 (Claude).** [The marked moduli companion](notes/2026-12-22-moduli-integration.md) merges the marked work of Codex and Claude into `companions/moduli` (one copy of each shared input), built only by `replay-joint.sh`. Import `Paper60Moduli`. It contains the rational marked curve and its points (`Weber.arithmetic_descent`), Lemma 5.4, the geometric CM comparison, §3, Proposition 4.1, Lemmas 5.3 and 5.5, Theorem 5.6, Claude's finite fibres, and Theorem 1.1 with Corollaries 1.2, 1.3, 10.4 and 10.6 on the marked curves (`MarkedCurve.theorem11` and following). The warm joint replay built 186 additional FLT modules, with the combined compatibility patch `companions/moduli/flt-moduli-lean-4.37.patch`, and 995 companion modules, and verified 5,406 standard axiom reports. Codex's `Paper60-Maps` (98 modules) then added the forgetful morphisms X_Δ(N) → X_Δ'(N) over ℚ, Lemma 5.2 (`Forget.lemma52`), Lemma 8.2 (`Forget.lemma82`), Proposition 6.10 (`OggPort.Scan.Exact.proposition610`) and Proposition 9.1 on the marked curves (`Forget.exists_proposition91`); the incremental joint replay passed with 5,922 standard reports. The 70 reviewed `L82*` modules of the Lemma 8.2 workers (`~/paper60-work/lemma82/FINAL.md`) prove the applications of Lemma 8.2 in Table 1 (with Codex's `L82LastOrders` for N = 75 and 192, all twelve unconditional). The release scope is frozen ([record](notes/2026-12-22-moduli-integration.md#release-scope-frozen)); its cold replay passed on 23 December ([record](notes/2026-12-22-moduli-integration.md#cold-release-replay-of-f993d2f)).

**21 December 2026 (Claude).** The [shared lists](notes/2026-12-20-lists-integration.md) register all 37 ordinary and 42 Table 1 orders, so `Scan.remainingOrders = []`. `Paper60.OggPort.Corollaries.classification : Paper60.AnalyticTheorem11` is `analyticTheorem11_of_empty_orders Scan.remainingOrders_eq_nil`, and `arithmetic ι` gives the classification on the Fourier fields for every embedding. The five corollaries are in [Paper60Corollaries](certificates/eighttrace/inert/Paper60Corollaries.lean) ([map](notes/2026-12-20-corollaries.md)). The joint replay through the corollaries passed 4,087 axiom reports, all standard. It reused the cold replay's FLT and Paper 63 builds. The [cold release replay of `3e6eb48`](notes/2026-12-20-lists-integration.md#cold-release-replay-of-3e6eb48) rebuilt everything from fresh clones and passed every step. It produced 2,367, 1,830, 186 and 4,087 axiom reports, all standard, and `leanchecker` replayed eight certificate modules, including `Paper60Corollaries`.

The [reference check](notes/2026-12-20-reference-check.md) compares the Lean references with `71261d1`. Lean's Table 1 indices 34 and 35 are printed rows 35 and 34 ([status](STATUS.md#table-1-indices-and-printed-rows)). Module and declaration names such as `ClaudeWork.Corollary105` keep the older §10 numbering; their docstrings give the current numbers.

**Current assignments** (Codex's [division of work](notes/2026-12-20-lists-integration.md), 20 December):

* **Claude** owns the shared imports, the build driver, the cold release replay, the axiom audit, the status pages and the manifest. New marked-curve modules go into `companions/moduli`; Claude adds them to `Paper60Moduli` and the manifest.
* **Codex** owns a single full-order theorem for the 28 Table 2 rows, the exact scan statistics of §§6–8, and the line-by-line audit of the remaining numbered claims (Remark 8.3, Remark 9.3 at 3 and 7, the CM factor of the Jacobian against the cusp space).

## Earlier checkpoints

**19 December 2026 integration (Claude).** [W2, X₀(29), X₀(31), X₀(60), X₀(61), Table 1 rows 4, 5, 29 and Codex’s local X₀(96)](notes/2026-12-19-w2-integration.md) are in the main library and audit. The shared list updates (§8(a) 30/37, Table 1 35/42, 73 of 87) were a ready patch, applied with the `SectionEightOrders` recount on 20 December.

**Assignments on 19 December.** [Opus at X₀(60)](notes/opus-x60-handoff.md) owns the ordinary order and Table 1 index 29. [Codex at level 63](notes/codex-level63-handoff.md) owns the two promising trace masks. The integrator owns the joint imports, audit, global scans and manifest. These targets remain open pending checked proofs.

[Remark 9.3 on the arithmetic Jacobian](notes/2026-12-17-arithmetic-cusps.md) is proved in the Fourier model. Import `CheckArithmeticCuspsRational` for `Paper60.OggPort.Cusps37.remark93_rational` with the Fricke labelling of the zero fibre. The [reduction theorem](companions/ogg-port/CheckArithmeticCuspsReduction.lean) gives exact order 21 at 5, 11 and 13. For other levels reuse the [place and Picard comparison](companions/ogg-port/CheckArithmeticCusps.lean). The four new modules passed kernel replay and 20 axiom checks.

[Every signed subgroup above 200](notes/2026-12-16-all-large-levels.md) is settled. Import `SectionSevenModularity` in the joint environment. [The new trace proofs](notes/2026-12-17-eisenstein.md) raise the lower bound to **1,354 of 1,449** in both realizations. After the five positive cases, `Paper60.OggPort.theorem11_iff_after_eisen` reduces exclusion to [90 pairs on 36 levels](certificates/eightpairs/open-jobs.csv).

For numerical work filter that CSV to `job = trace`. The good primes and CM inequalities are checked. The 66 trace rows reduce to 41 independent tests by inclusion and transfer. Start with the 12 remaining at 2, especially the four masks at 63. The conditional reduction [`theorem11_iff_residual_orders`](companions/gonality/SectionEightEisenResults.lean) uses `Scan.ResidualTraces` and the level-144 `Scan.DifferenceInput` to leave 12 ordinary and 11 Table 1 orders.

Opus work through `ed4928503ad2` is integrated, including the [first three ordinary cases](notes/2026-12-16-after56-integration.md), five more ordinary cases and both level-28 Table 1 rows. The [three lists](companions/ogg-port/CheckSectionEightCoverage.lean) reach **64 of 87**. Coordinate with Opus before taking any [remaining model or order task](notes/2026-12-17-order-integration.md#remaining-cases).

[All three parts of Proposition 4.1 and the §5 modularity criterion](notes/2026-12-16-positive-adjoints.md) are proved. Import `CheckPositiveCriterion` for `Paper60.OggPort.proposition41b_arithmetic`, `proposition41`, `modular_of_norm_difference` and `modularityCriterion`. For part (b) supply the strict difference of the two classical sums. No matrix or adjoint hypotheses remain.

The latest [level 96 proof](Paper60/X0Aut/Cusps96.lean) builds on `d138b16`. The modular group is self-normalizing. The [order-320 exclusion](Paper60/X0Aut/Exclude320.lean) leaves **64 or 192**. The [level-42 and level-56 proofs](notes/2026-12-16-x0-42-56-integration.md) are integrated through `1709afb`.

[The normal core and the one-cusp criterion](Paper60/X0Aut/Core96.lean) show that a nonmodular automorphism must send every cusp to a noncusp. At order 192 the normal core of the modular group has order 32 and excludes the translation by 1/4.

[The signature at order 192](Paper60/X0Aut/Signature96.lean) is (2,4,6). The full stabilizer of infinity has order four. A quadratic quotient excludes (3,3,4). Theorem `six_fixed` gives an automorphism of order six that fixes a noncusp. Its cube lies in the normal core.

From `lean/` replay the 41 focused checks with

```bash
lake build Paper60.X0Aut.Signature96
{
  echo 'import Paper60.X0Aut.Signature96'
  grep -E '^#print axioms Paper60\.(X0Aut\.(L96|Trace96|Five32)|SectionEight\.ThirtyFour|OpusBases\.X96Inf)\.' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

The general modular subgroup and full-diamond count are now in [ModularSubgroup](Paper60/ModularSubgroup.lean) and [ModularCount](Paper60/X0Aut/ModularCount.lean). The original modules still import them. This avoids rebuilding the level-63 canonical equations for level 96. This checkpoint used the focused Lake build and audit only.

[Ordinary bases, both tables and an earlier estimate](notes/2026-12-16-bases-integration.md) integrate the 37 Opus commits through `990a2fa8dee8` with `f6e6b0e9ad4c`. Read [the exact §8(a) orders](companions/ogg-port/CheckSectionEightOrdinary.lean), [the three list counts](companions/ogg-port/CheckSectionEightCoverage.lean) and [all 70 table bounds](companions/ogg-port/CheckOpusFourBounds.lean). Full orders are proved in 64 of the 87 manuscript list entries, with Table 2 counted separately. The Opus shift has handed back its work.

[Lemma 3.1(b), the intersection formula and the large-level application](notes/2026-12-16-conductor-intersections.md) extend `d21877e05a49`. Reuse [CheckConductorDescent](companions/ogg-port/CheckConductorDescent.lean) for the packet and every-lift arguments, [CheckIntersectionSingle](companions/ogg-port/CheckIntersectionSingle.lean) for the single trace and [CheckIntersectionApplications](companions/ogg-port/CheckIntersectionApplications.lean) for Proposition 4.1(a). In [SectionSevenModularity](companions/gonality/SectionSevenModularity.lean), `modular_above200_both` covers every signed subgroup outside the 58 levels, including the eleven pairs where point counting failed. The squarefree X₀ result covers every N > 200.

Reuse the [real twist exclusion and Lemma 3.1(a)](notes/2026-12-16-real-twists.md), [self-twist count](companions/ogg-port/CheckPacketCMBasis.lean), [CM and non-CM sums](companions/ogg-port/CheckClassicalCMTrace.lean) and [general criteria](notes/2026-12-16-hecke-geometry.md).

The [earlier integration](notes/2026-12-16-opus-integration.md) included [X₀(128)](Paper60/OpusFour/X128Full.lean), of order 128, and Table 2 indices 5 and 15 at levels 98 and 162.

[General arguments in §§3–5](notes/2026-12-16-general-galois.md) build on `4af5973`. Reuse [the gonality criterion](companions/ogg-port/CheckClassicalGonality.lean), [the squarefree X₀ theorem](companions/ogg-port/CheckSquarefreeGonality.lean) and [the two trace reductions](companions/ogg-port/CheckTraceModularity.lean). For the exclusion theorem one actual Frobenius lift suffices. For the full descent statement see [the all-lift criterion](companions/ogg-port/CheckGeneralDescent.lean).

The nine Opus commits after `890c620` through `1d47115` are integrated. [Section 8(a)](Paper60/X0Batch/README.md) has all 37 genera and modular subgroup orders, and full orders 96 at level 64 and 288 at level 144. Use [the Fourier-field results](companions/ogg-port/CheckX0Bases.lean) for the corresponding arithmetic statements.

[Five upper curves](companions/ogg-port/CheckOpusFourHecke.lean) have analytic descent and [unique Fourier-field restriction](companions/ogg-port/CheckOpusFourDescent.lean). [Table 1 indices 15, 18 and 28 are settled](companions/ogg-port/CheckTableOneGeometric.lean). Prove base modularity at 60 and 120 for indices 29 and 38. Both level-28 cases, indices 6 and 7, now follow from [the explicit models](Paper60/OpusBases/Genus4/All.lean).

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
* [Level 32](certificates/row32/README.md) and [level 40](certificates/row40/README.md). Rows 10 and 17 have genus five and full analytic order 32, all modular. The running total is [31 of 42](STATUS.md#table-1-at-levels-32-and-40).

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

## Earlier suggested assignments (17 December, now done)

Prove **|Aut X₀(96)| < 128** on the compact curve or on its Fourier field. The [final pair](Paper60/X0Aut/Exclude320.lean) leaves 64 and 192. Excluding 192 gives the exact order 64, and [the transfer to row 37](companions/ogg-port/CheckRow96.lean) gives 128 upstairs. The Frobenius argument at 5 is complete. Check for newer work before starting and use a separate file for the bound.

For order 192, study the conjugation action on the [order-32 core](Paper60/X0Aut/Core96.lean). The modular group has index three and the core has index six in the full group. Every order-three element must move the half translation by [`centralizer_half`](Paper60/X0Aut/Exclude320.lean). The [explicit witnesses](Paper60/X0Aut/Fricke96.lean) are the squares of the quarter translation, its Fricke conjugate and the product of the translation with Fricke. Use `six_fixed` to investigate which core involutions can occur as the cube of an order-six stabilizer generator. Such an involution has a noncuspidal fixed point and is centralized by an element of order three. The half translation and its modular conjugates fail these tests.

For an independent target use the [remaining indices](notes/2026-12-17-order-integration.md#remaining-cases). At 96 [the centralizer](Paper60/OpusBases/Descent96.lean) has order at most 96, but [Fricke conjugation](Paper60/OpusBases/Deck96Conj.lean) shows the deck group is not normal. At level 28 the base is settled for both covers.

## Earlier priority list (17 December, now done)

| Assignment | First deliverable | Where to work |
|---|---|---|
| **Level 144** | Use 5 for the index-four subgroup generated by 121 and 71. Prove `Scan.DifferenceInput` via the strict difference bound of 36. | [Scan comparison](companions/ogg-port/CheckScanCriterion.lean) and [numerical targets](companions/gonality/SectionEightTraceJobs.lean) |
| **Individual Hecke traces** | Start with the 28 cases at 2 in `Scan.openJobs`. Prove `TraceTest` on each indicated subgroup. The input CM bounds are checked. | [Proof map](notes/2026-12-16-individual-traces.md) and [list](certificates/eighttrace/trace-jobs.csv) |
| **Galois and geometric comparisons** | Apply the combined criterion to the §8 certificates. Both parts of Lemma 3.1 and all of Proposition 4.1 are proved. | [Next proofs](notes/2026-12-16-positive-adjoints.md#next-work) and [status](STATUS.md) |
| **Further small levels and assembly** | Resolve 12 ordinary cases, 11 Table 1 orders and 11 Table 2 orders. Connect the numerical alternatives to the geometric theorem and audit the corollaries. | [Current inventory](notes/2026-12-17-order-integration.md#remaining-cases) and [theorem status](STATUS.md) |

Keep the 40 trace-or-gonality cases separate from the 58 exceptions to the uniform CM estimate. All 58 are covered by 17 original character bounds, 13 sharper bounds and 28 common inert-prime arguments. The numerical scan gives 1,295 of the manuscript’s 1,362. Including the separate order results gives at least 1,354 pairs satisfying both conclusions. Coordinate shared model and Jacobian comparisons with the Ogg team.

## Remaining effort

Historical. The [post-81 estimate](notes/2026-12-17-costs-after81.md) is **$145–220 before Ogg** and **$320–455 overall** in historical API-equivalent dollars, assuming reusable Ogg exports. The [previous Codex estimate](notes/2026-12-17-order-integration.md#planning-estimate) was $330–465 overall.

## Verification and handback

* [The lists integration](notes/2026-12-20-lists-integration.md#checks) (`deefa7c`) passed the companion audit with 1,830 reports across 549 modules and the joint replay through the corollaries with 4,087 reports: 126 at `SectionSevenModularity`, 1,256 in the six family audits and 11 in `CorollaryAudit`. All 803 companion modules were compiled from scratch; Paper60, TauCeti and the FLT slices were reused.
* [The order integration](notes/2026-12-17-order-integration.md#verification) passed 2,318 main, 1,704 FLT and 1,712 joint axiom checks. The FLT and joint audits overlap. The new joint results also passed kernel replay.

* [Individual traces and the reduction to 61 tests](notes/2026-12-16-individual-traces.md#verification) passed 1,695 ordinary reports and 1,585 joint reports, including 84 at the joint root. The audits overlap.
* [Section 8, subgroup list and remaining numerical inputs](notes/2026-12-16-section-eight-cm.md#verification) passed 1,681 ordinary reports and 1,529 joint reports, including 66 at the joint root. The audits overlap. The new proofs and revised joint root also passed separate kernel replay.
* [All large levels](notes/2026-12-16-all-large-levels.md#verification) passed 1,546 ordinary companion reports and 1,331 joint reports, including 41 at the joint root. The audits overlap. The new proofs and revised joint root also passed separate kernel replay.

* The [CM and Hecke scans](notes/2026-12-16-cm-scan.md#verification) passed 1,486 ordinary companion reports and 1,168 joint reports. These audits overlap. The main project has no new imports for this step.
* [The positive pairing and the combined criterion](notes/2026-12-16-positive-adjoints.md#verification) passed 1,346 reports in 352 companion modules. All 19 new modules passed kernel replay.

* [Levels 42, 56 and 96](notes/2026-12-16-x0-42-56-integration.md#verification) passed 2,282 main and 1,297 companion reports.

* The [focused Lake builds](notes/2026-12-16-bases-integration.md#verification), full `Paper60.lean` import and [main audit](Audit.lean) passed **2,231** axiom checks including 155 for the new base and table results. The FLT companion passed **1,293** reports across 333 modules. The replay used cached dependencies including the large Section 6 scans.
* The [conductor and intersection replay](notes/2026-12-16-conductor-intersections.md#replay) checked 1,278 reports across 331 FLT companion modules and 913 across 263 joint modules with cached dependencies. All 70 new modules and the joint application passed separate kernel replay. The standalone [gonality companion](companions/gonality/README.md#reusing-the-proofs) previously passed 135 reports against Paper 63 at `d545bab`.
* [Earlier verification records](https://github.com/F-Najman/automorphisms_XDelta/blob/8597542e35704c793c98ea96c081711aded9df22/lean/HANDOFF.md#verification-and-handback) include the focused Brandt builds, sign arguments, and previous branch replays.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
