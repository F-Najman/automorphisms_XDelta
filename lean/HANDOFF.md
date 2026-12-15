# Paper 60 handoff for Codex and Claude Code

15 December 2026 · `codex/paper60-ribet-theta-33` · working manuscript `395e542`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. The five positive cases and their index-two statements are checked on the compact analytic curves. The general exclusion and geometric comparison are open. Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a theorem.

## Start here

This branch starts at `b640c6c`, which already includes the work through `8597542` from `claude/paper60-x1-30`. The current additions are the first two items.

* [CM newforms](notes/2026-12-15-theta-ray.md). The weight-two theta transformation law is proved. Exact newness holds at every squarefree predicted level. For the converse, a single ordinary split prime now yields a unique primitive match with the right prime support. The local ordinarity and exponent bounds remain open.
* [Level 33](certificates/row33/README.md). Table 1, zero-based row 11, has genus five and exactly eight analytic automorphisms, all modular. The running total is 17 of 42 full analytic orders.
* [Section 7](companions/gonality/SectionSeven.lean) at `8b5ca33` gives the strict gonality or trace alternative for every subgroup containing −1 above level 200. It also gives both numerical inputs for squarefree X₀. For general Δ the CM inequality here still assumes `RibetModulus` and excludes the 58 levels of Proposition 6.9. The 40 trace certificates and the 58 CM exceptions are different lists.
* [Level 30](certificates/row30/README.md) at `af23db6` gives all 16 automorphisms of the genus-five intermediate curve and all 32 on X₁(30). Both groups are entirely modular. The two descent images on X₀(30) coincide and have order eight. The earlier [group-theoretic analysis](notes/2026-12-15-x1-30-descent.md) explains why the intermediate curve's canonical system was useful. All eight explicit X₁ cases in §8(b) are now settled analytically.

Use a checkout containing this branch. From its root, verify the integrated tip and the focused results before starting a fresh topic.

```bash
git log -1 --oneline
git status --short --branch
cd lean
lake build Paper60.Row33.Classification Paper60.CMBridgeWork.ThetaExponents Paper60.CMBridgeWork.RayResidual
{
  echo 'import Paper60.Row33.Classification'
  echo 'import Paper60.CMBridgeWork.ThetaExponents'
  echo 'import Paper60.CMBridgeWork.RayResidual'
  grep -E '^#print axioms Paper60\.(table1_row11_genus_full_aut|CMBridgeWork\.IdealCharacters\.(thetaTransformationLaw|theta_newform_of_squarefree_level|MatchesAway.of_exponent_lt|exponent_le_residual))$' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

Check for newer work and create a fresh topic branch from the latest integrated tip. Coordinate ownership before starting. The [build instructions](README.md#build-and-audit) describe the optional Mathlib cache and separate companion replays. Use the pinned Lean 4.37.0-rc1, Mathlib `31ce06eaadf4` and Tau Ceti `0f7badd622bd`. Use the Najman Lean skill when available. The project instructions here also work without that skill.

## Suggested first assignment for a new agent

Read the [local criteria](notes/2026-12-15-theta-ray.md) and [CheckRibetOrdinaryMatch](companions/ogg-port/CheckRibetOrdinaryMatch.lean). Prove `Ribet.OrdinaryInput` on the **actual** rank-two Tate blocks. One split prime p > N² away from ND suffices for each form. The geometric entry point is [a nonzero quotient on which inertia acts trivially](companions/ogg-port/CheckRibetInertiaQuotient.lean). The [auxiliary-prime calculation](companions/ogg-port/CheckRibetSplitTrace.lean) supplies arbitrarily large split primes with nonzero coefficient. Its norm control is at a fixed auxiliary place. To use an ordinarity theorem, check the norm at the varying prime as well as the theorem’s nebentypus and residual hypotheses.

In parallel, prove `Ribet.RepeatedExponents` for the primitive Hecke characters matching away from finitely many primes. [ThetaExponents](Paper60/CMBridgeWork/ThetaExponents.lean) removes all primes except those shared by D and the norm or those with conductor loss on restriction to rational integers. A proof via the [residual-field criterion](companions/ogg-port/CheckRibetResidual.lean) is another route. Avoid assigning both routes the same local argument.

## Independent work in priority order

| Assignment | First deliverable | Where to work |
|---|---|---|
| **CM arithmetic** | Prove the inertia condition at one large split prime for each actual CM newform. Finite abelian extensions, Artin reciprocity, consistent Frobenius labels and the precision argument are available. | [Ordinary Tate condition](companions/ogg-port/CheckRibetInertiaOrdinary.lean) and [proof map](notes/2026-12-15-theta-ray.md) |
| **Exact level** | Finish the remaining local exponent bounds, or establish newness at all nonsquarefree predicted levels. | [Exact newness criteria](Paper60/CMBridgeWork/ThetaPrimitiveLevel.lean) and [matching](Paper60/CMBridgeWork/ThetaMatch.lean) |
| **Galois and geometric comparisons** | Supply ordinary irreducibility, general self-twist exclusions and twist conductors for the actual primitive blocks. Complete the marked correspondence and the CM quotient comparison. | [FLT companion](companions/ogg-port/README.md) and [status](STATUS.md) |
| **Further small levels and assembly** | Resolve ordinary X₀ cases and the remaining 25 full Table 1 orders. Connect the numerical alternatives to the geometric theorem and audit the corollaries. | [Inventory](notes/2026-12-12-section8-inventory.md) and [current refinements](STATUS.md) |

Keep the 40 trace-or-gonality cases separate from the 58 exceptions to the CM estimate. The 979 of 1,449 checked §8 numerical alternatives and the manuscript's 1,362 full criteria also measure different statements. Check shared results with the Ogg team before starting general integral models or specialization.

## Remaining effort

The [previous estimate](notes/2026-12-15-costs.md) before level 33 and the theta and ray proofs was $1,350 before Ogg comparisons and $1,750 including them. The 13 December Codex estimate was $1,930. These forecasts use the historical paid-agent scale.

## Verification and handback

* Rebuilt the 26 new [Row33](Paper60/Row33) modules and 16 new CM modules in fresh output directories using cached dependencies on the pinned Lean environment. All four generated level-33 files reproduced byte for byte. The full `Paper60.lean` import and [main audit](Audit.lean) passed **1,278** reports, including 36 focused level-33 checks. Earlier builds of the entire dependency tree saw memory pressure in `GenusEnumeration.Result`.
* The [full gonality companion](companions/gonality/README.md#reusing-the-proofs) previously passed **135** reports against Paper 63 at `d545bab`. The [FLT companion](companions/ogg-port/README.md#replay) passed **537** reports across 141 modules on the matched dependency cache. The main replay of the companion covered 140 modules, followed by the additional split-trace module and a check of the combined reports.
* [Earlier verification records](https://github.com/F-Najman/automorphisms_XDelta/blob/8597542e35704c793c98ea96c081711aded9df22/lean/HANDOFF.md#verification-and-handback) include the focused Brandt builds, sign arguments, and previous branch replays.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
