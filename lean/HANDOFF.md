# Paper 60 handoff for Codex and Claude Code

13 December 2026 · `codex/paper60-cusps-and-small-levels` · working manuscript `395e542`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. The five positive cases and their index-two statements are checked on the compact analytic curves. The general exclusion and geometric comparison are open. Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a theorem.

## Start here

This branch builds on `codex/paper60-ribet-count` at `47bb097`. It includes the [classification of X₁(24)](Paper60/SectionEight/Central48Classification.lean) at `1409553`, the [reduction of Remark 9.3](Paper60/Yang37Picard.lean) and [arithmetic checks for 40 residual levels](Paper60/SectionSeven/ResidualTraceFormula.lean). The compact analytic X₁(24) has exactly 16 automorphisms, all modular. The other two results still need comparisons described below.

From a new checkout directory run

```bash
git clone --branch codex/paper60-cusps-and-small-levels https://github.com/F-Najman/automorphisms_XDelta.git paper60-next
cd paper60-next
git switch -c work/remark93-principal
cd lean
lake build Paper60.SectionEight.Central80 Paper60.Yang37Picard Paper60.SectionSeven.ResidualTraceFormula
{
  printf '%s\n' 'import Paper60.SectionEight.Central80' 'import Paper60.Yang37Picard' \
    'import Paper60.SectionSeven.ResidualTraceFormula'
  grep -E '^#print axioms Paper60\.(Yang37\.|SectionEight\.Central(48[^.]*|80)\.|SectionSeven\.ResidualTraceFormula\.)' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

With an existing checkout, fetch the branch, inspect ongoing work and create a fresh topic branch at the latest integrated tip. Coordinate ownership before starting. The [build instructions](README.md#build-and-audit) describe the optional Mathlib cache and separate companion replays. Use the pinned Lean 4.37.0-rc1, Mathlib `31ce06eaadf4` and Tau Ceti `0f7badd622bd`. Use the Najman Lean skill when available. The project instructions here also work without that skill.

## Suggested first assignment for a new agent

Work on [`Yang37.PrincipalComparison`](Paper60/Yang37Picard.lean). Let D be `fourierDifference` on X₁(37). For n = 3, 7 and 21 prove that nD is principal exactly when its row coordinates belong to the [Yang lattice](Paper60/Yang37.lean). The finite calculation rules out membership for 3 and 7 and proves membership for 21. Thus a first milestone is the forward implication for n = 7, which would rule out order seven. For n = 21 only the reverse implication is needed.

The two analytic zero-cusp differences have the same order by the diamond action. [Fricke](Paper60/Yang37FibreFricke.lean) and [injectivity on cuspidal classes](Paper60/Yang37Inertia.lean) identify this order with that of D. The proof uses the elliptic stabilizers and needs no further descent of modular units to XΔ₃₇(37). The [marked fibres](Paper60/Yang37FibreMarked.lean) exhaust the two fibres over the standard cusps of X₀(37). Each marked cusp has [six distinct unramified lifts](Paper60/Yang37Fibre.lean). The theorem `remark93_of_principal_comparison` covers every point over zero other than the base cusp.

Read the [Ogg comparison](notes/2026-12-13-ogg-reuse.md). Test a specialized level-37 statement using `fullYangCuspidalEquiv` on the Ogg pin. Check the divisor representatives, deleted row (37,1) and scalar extension to the complex curve. A source comparison across pins still requires a checked transfer to Paper 60. Use a new Yang37-prefixed module and leave shared imports, audit and FLT patches to the integrator.

## Independent work in priority order

| Assignment | First deliverable | Where to work |
|---|---|---|
| **CM arithmetic, highest impact on §§6–7** | Prove the ray identity for general principal generators with a consistent split-prime labelling and D Norm(𝔣) ∣ N. The rational-generator case is done. `Ribet.Reciprocity` would imply `RibetModulus`, sufficient for the upper bound without theta modularity. | [CheckRibetRay](companions/ogg-port/CheckRibetRay.lean), [ray descent](Paper60/CMBridgeWork/RibetRay.lean), [proof map](notes/2026-12-13-cm-restriction.md) |
| **X₁(22) and X₁(30)** | Start with the unramified degree-five cover of X₀(22). Determine the normalizer of the deck group and bound possible conjugates. The degree-four cover at 30 is independent. | [Covers](Paper60/SectionEight/X1Covers.lean) and [the level 24 proof](Paper60/SectionEight/Central48Pair.lean) |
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

The $270 reduction spans two commits and several agents. The finite Yang proof adds no further deduction until its geometric comparison is established. See the [full estimate](notes/2026-12-13-costs.md) and [earlier $2,560 to $2,200 comparison](notes/2026-12-13-costs-baseline.md).

## Verification and handback

* The three modules above built together. All **98** focused axiom reports passed the checks in `verify.sh`. The [Sage replay](certificates/extra/verify_trace_formula.py) checked all 40 rows against the outstanding list, PARI cusp forms and cuspidal modular symbols. From `lean/` run `sage -python certificates/extra/verify_trace_formula.py`.
* The last combined main audit at `47bb097` recorded **797** reports. On this branch a build through the older level-63 dependency ran out of memory at `Level63CanonicalGeneratorsBatch13`. The level-24 proof now builds independently of that scan. The complete umbrella build and expanded main audit still need a replay with `bash verify.sh` from `lean/` on a machine with sufficient memory.
* The [previous companion replay](notes/2026-12-13-cm-restriction.md#replay) recorded **132** gonality and **462** FLT reports. These companion sources are unchanged on this branch. Neither companion is implied by the main audit. Follow the [FLT replay](companions/ogg-port/README.md#replay) or [gonality instructions](companions/gonality/README.md#reusing-the-proofs) when working there.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
