# Paper 60 handoff for Codex and Claude Code

14 December 2026 · `codex/paper60-x1-30` · working manuscript `395e542`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. The five positive cases and their index-two statements are checked on the compact analytic curves. The general exclusion and geometric comparison are open. Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a theorem.

## Start here

This branch builds on `codex/paper60-x1-22` at `963f102`. For the compact analytic X₁(30) and its genus-five intermediate curve, the [compatible orders](Paper60/SectionEight/ThirtyMiddleOrders.lean) are listed in [the status table](STATUS.md#in-progress-on-codexpaper60-x1-30). The [classification criterion](Paper60/SectionEight/ThirtyImages.lean) separates the even-index and index-three obstructions. Both are open.

The [classification of X₁(22)](Paper60/SectionEight/DiamondClassification.lean) gives exactly 20 automorphisms, all modular. Every automorphism descends to X₀(22). The four modular automorphisms of X₀(22) each have five lifts. No other base automorphism lifts. The [proof outline](STATUS.md#level-22-classification) explains the fixed-point argument.

The [classification of X₁(24)](Paper60/SectionEight/Central48Classification.lean) gives exactly 16 automorphisms, all modular. [Remark 9.3](notes/2026-12-13-remark93.md) is proved on the compact analytic curve at `46eadb8`, with the extension to either standard cusp fibre at `b2cdfcb`. The [arithmetic checks for 40 residual levels](Paper60/SectionSeven/ResidualTraceFormula.lean) still require the analytic trace comparison.

From a new checkout directory run

```bash
git clone --branch codex/paper60-x1-30 https://github.com/F-Najman/automorphisms_XDelta.git paper60-next
cd paper60-next
git switch -c work/x1-30-images
cd lean
lake build Paper60.SectionEight.ThirtyMiddleOrders Paper60.SectionEight.DiamondClassification Paper60.SectionEight.Central80
{
  printf '%s\n' 'import Paper60.SectionEight.ThirtyFour' 'import Paper60.SectionEight.ThirtySixConjugates' 'import Paper60.SectionEight.DiamondClassification' 'import Paper60.SectionEight.Central80'
  grep -E '^#print axioms Paper60\.(SectionEight\.(Thirty|DiamondMatrix\.|DiamondInvolution\.|Central80\.|DiamondCovers\.projective_index)|NearHurwitzWork\.exists_branch_finset_genus)' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

With an existing checkout, fetch the branch, inspect ongoing work and create a fresh topic branch at the latest integrated tip. Coordinate ownership before starting. The [build instructions](README.md#build-and-audit) describe the optional Mathlib cache and separate companion replays. Use the pinned Lean 4.37.0-rc1, Mathlib `31ce06eaadf4` and Tau Ceti `0f7badd622bd`. Use the Najman Lean skill when available. The project instructions here also work without that skill.

## Suggested first assignment for a new agent

For X₁(30), start with [Thirty.classification_iff_images](Paper60/SectionEight/ThirtyImages.lean). The modular subgroup has order 32. The cyclic group of four diamonds gives two [unramified double covers](Paper60/SectionEight/ThirtyCovers.lean) through the genus-five curve of Table 1, zero-based row 8. The base X₀(30) has genus three.

[Thirty.descent_alternatives](Paper60/SectionEight/ThirtySmallNormalizer.lean) proves descent for all candidates below 384. Failure would force full order 384, a centralizer of order 128 and three conjugate upper deck involutions. The [intermediate curve](Paper60/SectionEight/ThirtyMiddleOrders.lean) would have order 64 or 192, with exactly 64 liftable automorphisms. For the last descent case, analyze the action on the three conjugates and the cyclic stabilizers of the (2,3,8) signature. The [free pair obstruction](Paper60/SectionEight/ThirtyFreePair.lean) works in genus nine for two mutually normalizing cyclic groups of order four with all three involutions free. At order 192 the proof uses the centralizer order 64 to put the squares of its elements in the modular group. This step requires a new argument at 128.

**Next proof at order 384.** [Thirty.six_conjugates](Paper60/SectionEight/ThirtySixConjugates.lean) forces `N.index = 6` and `C.index = 3` if descent fails. Use [ThirtyFour.dependent](Paper60/SectionEight/ThirtyFour.lean) on the signs on G/C and G/N. If t² acts nontrivially on six letters, t fixes both letters above C and acts as a four-cycle on the rest. It transposes two blocks. One of the involutions w and tw transposes those blocks too, so it acts by two transpositions on six letters. These signs would be independent. This should put t² in the core of N. Then select one quartic generator for each of the three distinct conjugate squares. The three generators should commute by `ThirtyFreePair.commute_of_distinct_squares`. Adapt the square-count argument of ThirtyQuarticClosure to the subgroup generated by these three elements and use the free pair obstruction. These steps remain unproved.

The two classification tasks below still suffice independently of the remaining descent question.

1. Prove `¬ 16 ∣ Nat.card fullDescent.range`. The image consists of base automorphisms lifting all the way to X₁(30). It lies in `lowerDescent.range`, the group lifting to the middle curve. Proving that 16 does not divide the order of either this latter group or the full analytic group of X₀(30) would suffice. [Thirty.five_not_dvd_base](Paper60/SectionEight/ThirtyBase.lean) already excludes a factor of five. In the [order-320 case](Paper60/SectionEight/Thirty320.lean) the two base images coincide and have order 16.
2. Exclude exactly 48 liftable middle automorphisms. By the descent alternatives and the kernel of order two, this is precisely the order-96 case upstairs. If fewer than 16 base automorphisms lift to the middle curve, [Thirty.upper_alternatives](Paper60/SectionEight/ThirtyMiddle.lean) shows that the 48 would be the whole middle group. In that case the self-normalizing subgroup `U` allows [Central48.coset_action](Paper60/SectionEight/Central48Group.lean) to compute its normal core. The additional hypotheses in the level 24 proof need separate verification here.

An independent proof of order 16 for row 8 finishes both steps at once by [Thirty.classification_of_row_eight](Paper60/SectionEight/ThirtyReduction.lean). The 16 modular automorphisms already [lift twice each](Paper60/SectionEight/ThirtyLifts.lean). No comparison over the algebraic closure of ℚ is assumed.

## Independent work in priority order

| Assignment | First deliverable | Where to work |
|---|---|---|
| **CM arithmetic, highest impact on §§6–7** | Prove the ray identity for general principal generators with a consistent split-prime labelling and D Norm(𝔣) ∣ N. The rational-generator case is done. `Ribet.Reciprocity` would imply `RibetModulus`, sufficient for the upper bound without theta modularity. | [CheckRibetRay](companions/ogg-port/CheckRibetRay.lean), [ray descent](Paper60/CMBridgeWork/RibetRay.lean), [proof map](notes/2026-12-13-cm-restriction.md) |
| **X₁(30)** | Bound the liftable group on X₀(30) or exclude 48 liftable automorphisms on the middle curve. | [Descent images](Paper60/SectionEight/ThirtyImages.lean) and [remaining orders](Paper60/SectionEight/ThirtyOrders.lean) |
| **Residual X₀ computations** | Prove the comparison in `strictTrace_of_comparison` between twelve times the real trace of Tₚ² and `scaledSquareTrace N p` at the least good prime. The strict arithmetic inequality holds for all 40 rows. Direct trace or gonality certificates can also discharge individual cases. | [Formula](Paper60/SectionSeven/ResidualTraceFormula.lean), [level list](Paper60/SectionSeven/ExtraCoverage.lean) and [generators](certificates/extra/README.md) |
| **CM analytic direction** | Prove `ThetaTransformationLaw` for the convergent weight-two ideal series. Start with the lattice sum by ideal classes. The cusp decay, Hecke recurrences and newness reduction are available. | [ThetaForwardCusps](Paper60/CMBridgeWork/ThetaForwardCusps.lean) and [CM count](notes/2026-12-13-ribet-count.md) |
| **Galois and geometric comparisons** | Supply ordinary irreducibility, general self-twist exclusions and twist conductors for the actual primitive blocks. Complete the marked correspondence and the CM quotient comparison. | [FLT companion](companions/ogg-port/README.md) and [status](STATUS.md) |
| **Further small levels and assembly** | Resolve ordinary X₀ cases and the remaining 27 full Table 1 orders. Connect the numerical alternatives to the geometric theorem and audit the corollaries. | [Inventory](notes/2026-12-12-section8-inventory.md) and [current refinements](STATUS.md) |

Keep the 40 trace-or-gonality cases separate from the 58 exceptions to the CM estimate. The 979 of 1,449 checked §8 numerical alternatives and the manuscript's 1,362 full criteria also measure different statements. Check shared results with the Ogg team before starting general integral models or specialization.

## Remaining effort

The table retains the estimates from `47bb097`. No new cost estimate was made for this branch. These are rough forecasts of future paid-agent work. They do not measure actual charges or Codex plan usage and confer no authority to spend money. The provisional Ogg figure assumes reusable coauthor exports. Standalone Abramovich is already excluded.

| Work | At ba44ee5 | At 47bb097 |
|---|---:|---:|
| Numerical scans in Propositions 6.8 and 6.9 | $0 | $0 |
| Independent models and proofs | $235 | $180 |
| Galois, Hecke and modularity in §§3–5 | $450 | $450 |
| CM dimensions and Hecke certificates in §§6–8 | $560 | $360 |
| Large-level assembly | $15 | $15 |
| Small-level bounds, specialization and descent | $460 | $445 |
| Geometric theorem, corollaries and audit | $80 | $80 |
| **Subtotal before Ogg comparisons** | **$1,800** | **$1,530** |
| Deferred Ogg comparisons | $400 | $400 |
| **Total** | **$2,200** | **$1,930** |

The $270 reduction spans two commits and several agents. The table predates the analytic proof of Remark 9.3. See the [full estimate](notes/2026-12-13-costs.md) and [earlier $2,560 to $2,200 comparison](notes/2026-12-13-costs-baseline.md).

## Verification and handback

* The level 30 tower, level 22 and level 24 built with Lake. The additional ThirtyFour module compiled directly with pinned Lean. All **147** focused axiom reports for the level 30 work and the shared genus-five bounds passed the checks in `verify.sh` using the pinned environment. The preceding level 22 branch had **109** focused reports. These proofs are independent of the older genus enumeration.
* On the [preceding branch](https://github.com/F-Najman/automorphisms_XDelta/blob/becd76d/lean/HANDOFF.md), **126** focused reports covering level 24, Remark 9.3 and the residual trace formula passed. The changed level-37 files and `GeneralizedEta` were compiled directly with the pinned Lean environment. A Lake rebuild of the older `GenusEnumeration.Result` ran out of memory. For that dependency and the level-13 imports we reused compiled files from a checkout with matching source files. The [Sage replay](certificates/extra/verify_trace_formula.py) checked all 40 rows against the outstanding list, PARI cusp forms and cuspidal modular symbols. From `lean/` run `sage -python certificates/extra/verify_trace_formula.py`.
* The last combined main audit at `47bb097` recorded **797** reports. The level-24 and level-37 proofs can be checked independently of the level-63 scans. The complete umbrella build and expanded main audit still need a replay with `bash verify.sh` from `lean/` on a machine with sufficient memory.
* The [previous companion replay](notes/2026-12-13-cm-restriction.md#replay) recorded **132** gonality and **462** FLT reports. These companion sources are unchanged on this branch. Neither companion is implied by the main audit. Follow the [FLT replay](companions/ogg-port/README.md#replay) or [gonality instructions](companions/gonality/README.md#reusing-the-proofs) when working there.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
