# Paper 60 handoff for Codex and Claude Code

13 December 2026 · `codex/paper60-ribet-count` · working manuscript `395e542`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. The five positive cases and their index-two statements are checked on the compact analytic curves. The general exclusion and geometric comparison are open. Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a theorem.

## Start here

The branch integrates the earlier rank-two work, both Claude branches, the large-level work at `ba44ee5`, the character count at `652f965`, the CM and small-level results at `2034c8e`, and the finite Yang calculation. A copy of the old release alone will miss these results. From a new checkout directory run

```bash
git clone --branch codex/paper60-ribet-count https://github.com/F-Najman/automorphisms_XDelta.git paper60-next
cd paper60-next
git switch -c work/remark93-cusps
cd lean
lake build Paper60.SectionEight.Central80 Paper60.Yang37
printf '%s\n' 'import Paper60.Yang37' 'import Paper60.SectionEight.Central80' \
  '#print axioms Paper60.Yang37.order_in_Yang_quotient' \
  '#print axioms Paper60.SectionEight.Central80.card_aut_mem' | lake env lean -j2 -s65536 --stdin
```

With an existing checkout, fetch the branch, inspect ongoing work and create a fresh topic branch at the latest integrated tip. Coordinate ownership before starting. The [build instructions](README.md#build-and-audit) describe the optional Mathlib cache and separate companion replays. Use the pinned Lean 4.37.0-rc1, Mathlib `31ce06eaadf4` and Tau Ceti `0f7badd622bd`. Use the Najman Lean skill when available. The project instructions here also work without that skill.

## Suggested first assignment for a new agent

> Continue Paper 60 at Remark 9.3 on a separate branch. Read the [Ogg comparison](notes/2026-12-13-ogg-reuse.md) and [Yang37](Paper60/Yang37.lean). Work first on the actual pullback of the marked cusp divisors along X₁(37) → XΔ₃₇(37), where Δ₃₇ = ⟨8⟩. Match the paper's zero cusps to the Fourier labels, check the Fricke and inverse diamond conventions, and prove that the two pullbacks correspond to the computed orbit differences. Start by identifying the fibre and ramification multiplicities for one orbit. Use a new Yang37-prefixed module and keep changes to the common imports, audits and FLT patches with the integrator. Build your module, check the endpoint axioms and report the exact hypotheses.

The first useful geometric milestone is to rule out order seven. For that it suffices to identify the image in the explicit quotient and apply `Paper60.Yang37.no_seven_of_image`. The two independent remaining steps are as follows.

1. **Coordinates.** Relate the rational cuspidal classes to the integral presentation via Ogg's `fullYangCuspidalEquiv`, including the deleted row. Before attempting a large port, test a specialized level-37 statement on the Ogg pin. A source comparison between the two environments does not constitute a Lean import.
2. **Upper bound.** Show the two modular units descend. The signed exponents have passed all finite tests, including the generator values 122 and 106. Prove the unpowered transformation on the actual functions and identify their divisors downstairs. Then apply `order_of_image_of_upper`. The alternative is to prove injectivity using the two elliptic stabilizers. The cover has degree six, so pull–push alone cannot prove exact order 21.

If a large external comparison is required, leave a precise statement of that dependency, record any proved lemmas and take the independent X₁(24) task below. Keep the general Ogg comparison work deferred.

## Independent work in priority order

| Assignment | First deliverable | Where to work |
|---|---|---|
| **CM arithmetic, highest impact on §§6–7** | Prove the ray identity for general principal generators with a consistent split-prime labelling and D Norm(𝔣) ∣ N. The rational-generator case is done. `Ribet.Reciprocity` would imply `RibetModulus`, sufficient for the upper bound without theta modularity. | [CheckRibetRay](companions/ogg-port/CheckRibetRay.lean), [ray descent](Paper60/CMBridgeWork/RibetRay.lean), [proof map](notes/2026-12-13-cm-restriction.md) |
| **X₁(24), best self-contained target** | Exclude 48 from `Central80.card_aut_mem`. Assuming 48, prove the coset action of the self-normalizing subgroup of order 16 has image S₃ and kernel of order eight. The subsequent [case split](notes/2026-12-13-cm-restriction.md#section-8) is a proposal. Finish the analytic analogue of [X₁(21)](Paper60/SectionEight/Central21.lean). | New `Paper60/SectionEight/Central48*.lean`, starting from [Central24](Paper60/SectionEight/Central24.lean) and [Central80](Paper60/SectionEight/Central80.lean) |
| **Residual X₀ computations** | Obtain further strict trace or gonality bounds from the 40 levels in `outstandingX0`. Prefer reusable divisor certificates. Check the prime stays good after transfer and prove the exact strict inequality. | [Level list](Paper60/SectionSeven/ExtraCoverage.lean) and [generators](certificates/extra/README.md). Use disjoint levels and leave list updates to the integrator. |
| **CM analytic direction** | Prove `ThetaTransformationLaw` for the convergent weight-two ideal series. Start with the lattice sum by ideal classes. The cusp decay, Hecke recurrences and newness reduction are available. | [ThetaForwardCusps](Paper60/CMBridgeWork/ThetaForwardCusps.lean) and [CM count](notes/2026-12-13-ribet-count.md) |
| **Galois and geometric comparisons** | Supply ordinary irreducibility, general self-twist exclusions and twist conductors for the actual primitive blocks. Complete the marked correspondence and the CM quotient comparison. | [FLT companion](companions/ogg-port/README.md) and [status](STATUS.md) |
| **Further small levels and assembly** | Resolve X₁(22), X₁(30), ordinary X₀ cases and the remaining 27 full Table 1 orders. Connect the numerical alternatives to the geometric theorem and audit the corollaries. | [Inventory](notes/2026-12-12-section8-inventory.md) and [current refinements](STATUS.md) |

Keep the 40 trace-or-gonality cases separate from the 58 exceptions to the CM estimate. The 979 of 1,449 checked §8 numerical alternatives and the manuscript's 1,362 full criteria also measure different statements. Check shared results with the Ogg team before starting general integral models or specialization.

## Remaining effort

These are rough forecasts of future paid-agent work. They do not measure actual charges or Codex plan usage and confer no authority to spend money. The provisional Ogg figure assumes reusable coauthor exports. Standalone Abramovich is already excluded.

| Work | At ba44ee5 | Current |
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

* The new main audit passed **797** reports, including all nine [Yang37](Paper60/Yang37.lean) checks. The module was built with Lake and the main import was recompiled with Lean. The declaration audit reused the unchanged numerical scan caches. A clean rebuild of all large scans was not performed. For a full replay run `bash verify.sh` from `lean/` with adequate memory.
* The [previous companion replay](notes/2026-12-13-cm-restriction.md#replay) recorded **132** gonality and **462** FLT reports. These companion sources are unchanged in the Yang update. Neither companion is implied by the main audit. Follow the [FLT replay](companions/ogg-port/README.md#replay) or [gonality instructions](companions/gonality/README.md#reusing-the-proofs) when working there.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
