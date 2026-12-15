# Paper 60 handoff for Codex and Claude Code

15 December 2026 · `codex/paper60-brandt-level30` · working manuscript `395e542`

**Goal.** Prove Theorem 1.1 and its corollaries for the geometric curves over the algebraic closure of ℚ. The five positive cases and their index-two statements are checked on the compact analytic curves. The general exclusion and geometric comparison are open. Check the [Lean target](Paper60/MainStatement.lean), [theorem status](STATUS.md) and [contributor instructions](AGENTS.md) before choosing a theorem.

## Start here

This branch includes the three commits through `8597542` from `claude/paper60-x1-30`, built on `codex/paper60-x1-30` at `1a9aa10`. It includes the [descent proof](Paper60/SectionEight/ThirtyDescent.lean) and [Brandt certificates](notes/2026-12-15-brandt-traces.md) for all 40 remaining X₀ levels. Two further results close the outstanding numerical and level-30 questions.

* [Section 7](companions/gonality/SectionSeven.lean) at `8b5ca33` gives the strict gonality or trace alternative for every subgroup containing −1 above level 200. It also gives both numerical inputs for squarefree X₀. For general Δ the CM inequality here still assumes `RibetModulus` and excludes the 58 levels of Proposition 6.9. The 40 trace certificates and the 58 CM exceptions are different lists.
* [Level 30](certificates/row30/README.md) at `af23db6` gives all 16 automorphisms of the genus-five intermediate curve and all 32 on X₁(30). Both groups are entirely modular. The two descent images on X₀(30) coincide and have order eight. The earlier [group-theoretic analysis](notes/2026-12-15-x1-30-descent.md) explains why the intermediate curve's canonical system was useful. All eight explicit X₁ cases in §8(b) are now settled analytically.

For a new checkout run

```bash
git clone --branch codex/paper60-brandt-level30 https://github.com/F-Najman/automorphisms_XDelta.git paper60-next
cd paper60-next
git switch -c work/next-paper60
cd lean
lake build Paper60.Row30.Tower Paper60.SectionSeven.Brandt.Coverage
{
  echo 'import Paper60.Row30.Tower'
  echo 'import Paper60.SectionSeven.Brandt.Coverage'
  grep -E '^#print axioms Paper60\.(Row30\.|table1_row8_genus_full_aut|SectionSeven\.numericalAbove200_complete)' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

With an existing checkout, fetch the branch, inspect ongoing work and create a fresh topic branch at the latest integrated tip. Coordinate ownership before starting. The [build instructions](README.md#build-and-audit) describe the optional Mathlib cache and separate companion replays. Use the pinned Lean 4.37.0-rc1, Mathlib `31ce06eaadf4` and Tau Ceti `0f7badd622bd`. Use the Najman Lean skill when available. The project instructions here also work without that skill.

## Suggested first assignment for a new agent

Start from [CheckRibetRay](companions/ogg-port/CheckRibetRay.lean). Write down the ray identity needed for a general principal generator, and separate the local algebraicity input at the Tate prime from the finite conductor estimates. The rational-generator special case is already formalized. Keep the choice of primes above split rational primes consistent throughout. The end goal is `Ribet.Reciprocity` and then `RibetModulus`. This is the shortest known route to the general CM upper bound.

For an independent small-level assignment, test whether the quadratic relations on a genus-five row such as row 11 at level 33 have a finite projective stabilizer of the required size. First check the actual subgroup and canonical model. The [canonical action](Paper60/Row30/Canonical.lean) is reusable. The three Hessians and the discriminant and kernel computations are specific to row 8.

## Independent work in priority order

| Assignment | First deliverable | Where to work |
|---|---|---|
| **CM arithmetic, highest impact on §§6–7** | Prove the ray identity for general principal generators with a consistent split-prime labelling and D Norm(𝔣) ∣ N. The rational-generator case is done. `Ribet.Reciprocity` would imply `RibetModulus`, sufficient for the upper bound without theta modularity. Artin reciprocity is already available at the pin: Tau Ceti's `TauCeti.ClassFieldTheory.rayClassArtinMap`, with the splitting law `isArithFrobAt_rayClassArtinMap_idealClass` (module `ClassFieldTheory.Global.AdmissibleModulus.Reciprocity`; compiled, only the three standard axioms, checked 15 Dec). It applies to finite abelian extensions, so the p-adic character must be passed through its finite quotients. What is missing is local algebraicity of the character at p (its infinity type), and the conductor exponents at the primes dividing N. No library we know of has local algebraicity. Porting NYLL ClassFieldTheory would duplicate Tau Ceti (see the shared library index). | [CheckRibetRay](companions/ogg-port/CheckRibetRay.lean), [ray descent](Paper60/CMBridgeWork/RibetRay.lean), [proof map](notes/2026-12-13-cm-restriction.md) |
| **CM analytic direction** | Prove `ThetaTransformationLaw` for the convergent weight-two ideal series. Start with the lattice sum by ideal classes. The cusp decay, Hecke recurrences and newness reduction are available. | [ThetaForwardCusps](Paper60/CMBridgeWork/ThetaForwardCusps.lean) and [CM count](notes/2026-12-13-ribet-count.md) |
| **Galois and geometric comparisons** | Supply ordinary irreducibility, general self-twist exclusions and twist conductors for the actual primitive blocks. Complete the marked correspondence and the CM quotient comparison. | [FLT companion](companions/ogg-port/README.md) and [status](STATUS.md) |
| **Further small levels and assembly** | Resolve ordinary X₀ cases and the remaining 26 full Table 1 orders. Connect the numerical alternatives to the geometric theorem and audit the corollaries. | [Inventory](notes/2026-12-12-section8-inventory.md) and [current refinements](STATUS.md) |

Keep the 40 trace-or-gonality cases separate from the 58 exceptions to the CM estimate. The 979 of 1,449 checked §8 numerical alternatives and the manuscript's 1,362 full criteria also measure different statements. Check shared results with the Ogg team before starting general integral models or specialization.

## Remaining effort

The [updated estimate](notes/2026-12-15-costs.md) is $1,350 before Ogg comparisons and $1,750 including them. The 13 December Codex estimate was $1,930. These forecasts use the historical paid-agent scale.

## Verification and handback

* All 27 modules in [Row30](Paper60/Row30) were rebuilt from source in a fresh output directory with pinned Lean. The imported dependencies were cached. Both certificate files regenerated byte for byte. The full `Paper60.lean` import and [main audit](Audit.lean) passed **1,176** axiom reports, including 39 focused level-30 reports. A clean rebuild of the entire dependency tree was not run. Earlier full rebuilds had memory pressure in `GenusEnumeration.Result`.
* The [full gonality companion](companions/gonality/README.md#reusing-the-proofs) was replayed against Paper 63 at `d545bab` and passed **135** reports. The unchanged [FLT companion](companions/ogg-port/README.md#replay) last recorded **462** reports on the previous pin-matched replay. This integration did not rerun FLT.
* [Earlier verification records](https://github.com/F-Najman/automorphisms_XDelta/blob/8597542e35704c793c98ea96c081711aded9df22/lean/HANDOFF.md#verification-and-handback) include the focused Brandt builds, sign arguments, and previous branch replays.
* Build each changed module on its own pin. Inspect hypotheses and `#print axioms` for every endpoint. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A theorem conditional on the target input remains conditional.
* Send the integrator the branch, commit, file list, named declarations, unresolved hypotheses and replay commands. The integrator owns `Paper60.lean`, `Audit.lean`, shared certificate lists, FLT patches and status. After staging all new files, regenerate the repository checksums from the repository root with `bash code/make_manifest.sh`, stage `MANIFEST.sha256`, and run `sha256sum -c MANIFEST.sha256`.
