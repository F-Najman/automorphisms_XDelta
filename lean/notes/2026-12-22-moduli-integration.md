# The marked moduli companion: integration and warm joint replay

22 December 2026 · branch `claude/paper60-integrate-w3`, from `ca86d89` · Claude Code (Claude Opus 5.5).
Nothing is pushed.

This merges the marked moduli work of Codex and Claude into one joint-stage companion,
[`companions/moduli`](../companions/moduli/README.md), with one copy of each shared module, and
replays it with the classification and the corollaries. Import `Paper60Moduli`.

## What was merged

| Group | Modules | Source |
|---|---:|---|
| Finite fibres and marked fields (Claude) | 40 | `~/paper60-work/descent`, as audited in `NOTE-2026-12-22-finite-fibres.md` (sha256 `fa9b2c7354dba3b9…`) |
| Arithmetic comparison and Lemma 5.4 (Codex) | 59 + 6 | `Paper60-Arithmetic` (`Proof`, `Ramification`) |
| Geometric CM comparison (Codex) | 25 | `Paper60-Algebraicity` (`Paper60-Algebraicity.patch`, sha256 `ba50370c…`) |
| §3 and Lemmas 5.3 and 5.5 (Codex) | 39 | `Paper60-Sections` |
| Proposition 4.1 and Theorem 5.6 (Codex) | 14 | `Paper60-Criterion` (`Integration.patch`, `Documentation.patch`) |
| Theorem 1.1 and the corollaries on the marked curve | 2 | `MarkedTheorem11` (Claude), `MarkedAgreement` (Codex, `Paper60-Overview`) |
| Umbrella | 1 | `Paper60Moduli` |

All packages are in `~/Documents/Codex/2026-12-19/3-2/outputs`. Their `SHA256SUMS` were checked
before copying. The 16 arithmetic inputs that are copies of descent modules are not duplicated.
Fifteen are byte-identical to the descent files; `FibreRed` is the newer descent version with
`exists_red_all`, which Codex's combined build used.

Two files differ from the packages. `WeightedElliptic` and `WeberCurve` use
`PeriodPair.weierstrassCurveFLT` and `PeriodPair.weierstrassCurve_aᵢFLT`, the names that
`prepare_joint.py` gives these FLT declarations in the joint slice (TauCeti has the same names).

The ten audit files in `companions/moduli/audit` are the packages' endpoint files and joint
tests, and `FibreEndpoints`, which collects the 111 `#print axioms` lines of the descent modules.

## FLT and the build driver

* `companions/moduli/flt-moduli-lean-4.37.patch` concatenates Codex's five FLT compatibility
  patches (`FLT-437`, `FLT-extra`, `FLT-algebraicity` and the `FLT-proof.patch` files of the
  arithmetic and sections packages), 30 FLT files with no overlap. Codex's
  `Paper60-Criterion/FLT-integration.patch` then repaired one proof in it
  (`topIso_morphismRestrict_appTop_topIso`), which fails under the joint option
  `backward.isDefEq.respectTransparency.types=false`. The patch changes proofs only.
* `prepare_joint.py --patch FILE` applies such patches to the staged copies before the renames.
  The prepared FLT checkout stays as `replay.sh` left it. Patched modules are never copied from
  the cache.
* `replay-joint.sh` collects FLT roots and TauCeti/Paper60 lake targets from `companions/moduli`
  as well, and passes the patch.
* `verify-full.py --corollaries` adds `companions/moduli` as a root and `Paper60Moduli` as a
  target. `Paper60Moduli`, like the first target, must print every `#print axioms` report in its
  source. Files in `audit` directories are not modules; the moduli audits run after the family
  audits and `CorollaryAudit`.

## Warm joint replay

`/data/fnajman/paper60-w3/run-w3.sh` ran `replay-joint.sh` on private copies of the prepared FLT
checkout `~/paper60-work/flt` and of the joint objects `~/paper60-work/joint-work` of the w2 warm
run, under `/data/fnajman/paper60-w3`, with Paper 63 from
`~/paper60-replay/formalization_papers/gonality-density`. The shared copies were not modified.
It ran under `flock .lake/claude-build.lock` and a `systemd-run` scope with `MemoryMax=220G`,
with three companion workers and five FLT workers. Log: `/data/fnajman/paper60-w3/logs/joint-1.log`.

| Stage | Time | Result |
|---|---|---|
| Lake targets | 11:37–13:18 | 244 library modules rebuilt in this checkout, which had last been built at `deefa7c`. Eighteen Lean files changed in `3e6eb48` (docstrings such as the one of `NormalizerOrder`). |
| FLT slice | 13:18–13:20 | 7,335 modules staged, 911 with renames or patches; 186 built, 7,149 up to date, 0 failed |
| Companions | 13:20–14:16 | 995 modules: 430 built, 565 up to date, 0 failed |
| Audits | 14:16–14:18 | six family audits, `CorollaryAudit` and the ten moduli audits |

The run took 2 h 40 min and returned 0. The 995 modules are the 803 of the earlier joint replay,
the 186 moduli modules and six ogg-port checks first reached through the moduli files
(`CheckArithmeticCusps`, `CheckArithmeticCusps37`, `CheckArithmeticCuspsRational`,
`CheckFrickeCyclotomicDescent`, `CheckPaper60DiamondNormalization`, `CheckRealTwistRestriction`).

All 5,406 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. They include 126
from `SectionSevenModularity`, all 42 of `Paper60Moduli`, 1,256 from the family audits (128, 258,
376, 212, 49 and 233, as before), 11 from `CorollaryAudit` and 947 from the moduli audits:
`ArithmeticEndpoints` 373, `CMEndpoints` 77, `CriterionEndpoints` 78, `CriterionJoint` 42,
`CriterionStatements` 2, `FibreEndpoints` 111, `FibreJoint` 7, `RamificationEndpoints` 9,
`SectionsEndpoints` 226 and `SectionsJoint` 22.

`/data/fnajman/paper60-w3/leanchecker.sh` then replayed all 186 moduli modules with `leanchecker -v` from
the joint objects (four at a time, 11 min, 14:18–14:29): no failures. Logs are in
`/data/fnajman/paper60-w3/logs/leanchecker/`.

This was not a cold replay. Companion objects whose sources and local imports were unchanged
were reused from the `deefa7c` warm run, although the library under them was rebuilt for
docstring changes. A cold release replay of this branch is a separate step.

## Theorem 1.1 on the marked curve

`MarkedTheorem11` transfers the classification to every `Arithmetic.RationalCurve N Δ κ`. Such a
curve over ℚ exists (`rationalCurve_nonempty`), and its geometric points away from `j = ∞` are the
marked pairs (`Weber.arithmetic_descent`). An automorphism of its geometric fibre is modular when
its pullback to `F_Δ` is (`IsFourierModular`); `isModular_iff_push` shows that the direction of
the identification does not matter, and `MarkedAgreement.isModular_iff_criterion` identifies this
predicate with the one of the criterion. The group law is composition (`mul_def`).

* `MarkedCurve.theorem11`: the classification for every rational model, and genus 9 with 96
  automorphisms, 48 of them modular, at level 63.
* `corollary12`, `corollary13`, `corollary104` and `corollary106`; Corollary 3.4 on the marked
  curve is `SectionThree.marked34`. `exceptional_index_two` gives index two at the five
  exceptional pairs.
* `MarkedAgreement.criterion_on_marked` is Theorem 5.6 with the same predicate.

In `MarkedTheorem11` the comparisons with `X₀(N)` in Corollaries 1.2 and 10.4 use the inclusion
`F₀ ⊆ F_Δ` of function fields. Codex's `MFMarkedCorollaries` (below) gives them with the
forgetful morphism of curves.

## Forgetful maps, Lemmas 5.2 and 8.2, Propositions 6.10 and 9.1

22 December 2026, after `c0c7eb8`. Codex's package `Paper60-Maps` (`Integration.patch`,
`Documentation.patch`; `SHA256SUMS` checked) adds 98 flat modules, imported through
`Paper60Maps` from `Paper60Moduli`, 21 more reports in `Paper60Moduli` and the audits
`MapsEndpoints` (361 declarations) and `MapsStatements`. Codex had tested the patches against the
186 modules of `c0c7eb8`; all 186 hashes matched. No new FLT module or repair was needed.

* `MFFunction`, `MFMark`, `MFStructure`, `MFModels`: for −1 ∈ Δ ≤ Δ' the finite flat forgetful
  morphism `X_Δ(N) → X_Δ'(N)` over ℚ of degree [Δ' : Δ], compatible with the j-maps, inducing the
  Fourier inclusion on function fields, enlarging the marking orbit (also over j = 0, 1728) and
  with the cusp fibre as the inverse image of the cusp fibre.
* `Forget.lemma52` (Lemma 5.2, every genus), `Forget.lemma82` (Lemma 8.2 with both hypotheses),
  `MFMarkedCorollaries` (Corollaries 1.2 and 10.4 with commuting squares of curves).
* `Forget.exists_proposition91` (Proposition 9.1 on compatible level-63 models).
* `OggPort.Scan.Exact.proposition610` (Proposition 6.10): 63 failures at 26 of 55 levels among
  1,842 proper signed subgroups.

The incremental joint replay (`run-w3.sh 2`, 14:44–14:54, log `/data/fnajman/paper60-w3/logs/joint-2.log`)
staged the same 7,335 FLT modules (all up to date) and built 99 companion modules (994 up to date,
0 failed). All 5,922 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`,
including all 63 of `Paper60Moduli`, 361 of `MapsEndpoints` and 4 of `MapsStatements`.
`leanchecker -v` replayed the 99 new or changed modules (logs in
`/data/fnajman/paper60-w3/logs/leanchecker-maps/`): no failures.

## Remaining

* A cold release replay of this branch, after the scope is frozen.
* The individual applications of Lemma 8.2 (Table 1, marks a and b) are supplementary.
* The coverage items listed in Codex's overview (§§7–8 scan statistics, Remark 8.1 models,
  Remark 8.3 centralizers, Remark 9.3 at 3 and 7, Lemma 10.3 for general h, Table 2).
