# The marked moduli companion: integration and warm joint replay

22 December 2026 · branch `claude/paper60-integrate-w3`, from `ca86d89` · Claude Code (Claude Opus 5.5).
The [cold release replay](#cold-release-replay-of-f993d2f) of `f993d2f` passed on 23 December; the release
is on `main` with the tag `lean-2026-12-23`.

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

## Applications of Lemma 8.2

22 December 2026, 14:30–17:00. Three Claude Opus 5.5 workers and a coordinating Claude Opus 5.5
session in `~/paper60-work/lemma82` proved the applications of `Forget.lemma82` to the twelve curves
marked a) and b) in Table 1. The coordinator reviewed every module and listed 70 in
`~/paper60-work/lemma82/FINAL.md` (sha256 `10135d1bc6867d81…`), with byte-identical flat copies and
`SHA256SUMS` in its `integrated/` directory. All 70 were copied into `companions/moduli`;
`L82Summary` is the single sink and is imported from `Paper60Moduli`. `audit/L82Endpoints.lean`
collects the 192 distinct `#print axioms` lines of these modules. Before the integration, copies of
all 70 compiled on the w3 joint objects with standard axioms only.

| N | Δ | Table 1 | Lemma 8.2 | Δ′ | Lean (`Paper60.Lemma82.Summary`) |
|---|---|---|---|---|---|
| 40 | ⟨−1, 39, 21⟩ | 16 | a) | (ℤ/40)ˣ | `row40` |
| 48 | ⟨−1, 25, 47⟩ | 23 | a) | (ℤ/48)ˣ | `row48` |
| 60 | ⟨−1, 43, 11⟩ | 29 | a) | (ℤ/60)ˣ | `row60` |
| 69 | ⟨−1, 44⟩ | 32 | a) | (ℤ/69)ˣ | `row69` |
| 72 | ⟨−1, 23, 53⟩ | 33 | a) | (ℤ/72)ˣ | `row72a` |
| 72 | ⟨−1, 47⟩ | 34 | a) | (ℤ/72)ˣ | `row72b` |
| 75 | ⟨−1, 59⟩ | 36 | a) | ⟨±1, 4, 26⟩ | `row75` and `orders75` (Codex, below) |
| 96 | ⟨−1, 43, 95⟩ | 37 | a) | (ℤ/96)ˣ | `row96` |
| 120 | ⟨−1, 7, 71, 61⟩ | 38 | a) | (ℤ/120)ˣ | `row120` |
| 128 | ⟨−1, 25, 127⟩ | 39 | b) | (ℤ/128)ˣ | `row128` |
| 144 | ⟨−1, 11, 71⟩ | 40 | b) | (ℤ/144)ˣ | `row144` |
| 192 | ⟨−1, 91, 191⟩ | 41 | a) | (ℤ/192)ˣ | `row192`; `row192_full` and `orders192` (Codex, below) |

The Table 1 column is the entry number used in `FINAL.md`; its relation to the printed row numbers was not rechecked here. Except where noted, each `row`
theorem gives the conclusion of Lemma 8.2 (`DescentConclusion`) and the modularity of every
geometric automorphism of the marked curve, derived through Lemma 8.2 from modularity on the base.
In the 70 worker modules, `row192` states only the descent conclusion (the modularity of the base
X₀(192) was not available), and N = 75 is reduced (`row75_of`) to `Lemma82.CuspTests75`: on
S₂(Γ_Δ(75)) (dimension 17), with D = ⟨11⟩ and T = T₁₁, (T − 2)(T + 4) f = 0 when D f = f and
T f = 0 when D f = −f. The workers checked it in Magma 2.30-1 only (eta quotients do not span the
quartic-character part); Codex's modules below prove it in Lean and supply X₀(192). The `_intermediate` theorems (index-two Δ′) and the conditional forerunners `row40_of`,
`row72b_of`, `row128_of`, `row144_of` and `row192_of` are kept; `L82Level72Paper`, conditional on
`CuspTests72d7`, is superseded by `Level72Full.lemma82_72_47`. These applications are supplementary:
the orders of all twelve curves were already proved by other arguments.

At 17:30 Codex handed over `Paper60-Level75` (`CONTENTS.sha256` checked; Codex compared all 98 Maps
and 70 Lemma 8.2 sources with this checkout first). Its 14 modules (`L75*`, `L192Base`,
`L192BaseSix`, `L192Full`, `L82LastOrders`) close both remaining cases. `Lemma82.cuspTests75` proves
`CuspTests75` from 17 simultaneous eigenvectors built from weight-one Eisenstein series with
quartic characters (coefficients checked in the Gaussian integers), and `Lemma82.lemma82_75` and
`Summary.row75` follow. `X0Aut.X0_192_full_aut` proves that X₀(192) (genus 21) has exactly the 192
modular automorphisms, by the Hurwitz gap, Riemann–Hurwitz and a modular automorphism of order six
with a fixed point; `Summary.row192_full` adds modularity at N = 192. `Summary.orders75` and
`Summary.orders192` give, for arbitrary marked models and embeddings, descent, modularity on both
curves and the orders 240 and 120 (N = 75, base Table 2 entry 2) and 384 and 192 (N = 192, base
X₀(192)). `L82LastOrders` is imported from `Paper60Moduli` next to `L82Summary`;
`audit/L82Endpoints.lean` adds the eight reports Codex listed, and Codex's `Audit.lean`, which
checks the exact statements of all twelve applications together, is `audit/L82AllTwelve.lean`
(the only change: its 12 short `#print axioms Summary.rowN` names are fully qualified, since the
driver matches names exactly). Codex's `Dependencies.lean` stays outside the release, as Codex
asked. With these, all twelve applications include modularity without a remaining premise.
Codex's handoff mentions manuscript revision `fd7834f`; the references in this note were checked
against `71261d1` only.

The incremental joint replay (`run-w3.sh 3`, 17:00–17:22) rebuilt 91 library modules that the new
imports reach and that were last built before `3e6eb48`, left the 7,335 FLT modules up to date, and
built 71 companion modules (the 70 and `Paper60Moduli`; 1,092 up to date, 0 failed). Its audit of
`L82Endpoints` failed only because the first version of that file printed short names that resolve
inside `namespace Paper60.Lemma82` but not at top level. The file was regenerated from the fully
qualified names in the build logs (192 names; for every module the number of reports equals the
number of `#print axioms` lines). The rerun (`run-w3.sh 4`, everything up to date) verified the 192
reports of `L82Endpoints`; all 6,306 axiom reports use only `propext`, `Classical.choice` and
`Quot.sound`. `leanchecker -v` then replayed the 70 modules and `Paper60Moduli` (logs in
`/data/fnajman/paper60-w3/logs/leanchecker-l82/`, the longest 12 min): no failures.

For Codex's 14 modules the incremental replay (`run-w3.sh 5`, 17:40–17:46) built them and
`Paper60Moduli` (15 built, 1,162 up to date, 0 failed) and verified 161 reports in `L82AllTwelve`,
200 in `L82Endpoints` and all 63 of `Paper60Moduli`. All 6,493 axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`. `leanchecker -v` replayed the 15 modules (logs in
`/data/fnajman/paper60-w3/logs/leanchecker-l75/`): no failures. Every one of the 368 moduli modules
has now been replayed by `leanchecker` from its current object.

## Release scope (frozen)

The release is the commit that contains this paragraph, on `claude/paper60-integrate-w3`. Its cold
replay is `/data/fnajman/paper60-release-w3/driver.sh COMMIT`: fresh clones of this branch, of FLT at
`6e837e75` (GitHub) and of Paper 63 at `d545bab`, Mathlib caches only, then `verify.sh`, `replay.sh`,
the Paper 63 build, `verify-full.py`, `replay-joint.sh` through `Paper60Corollaries` and
`Paper60Moduli` with all family, corollary and moduli audits, and `leanchecker -v` on the eight
certificate modules and on every module of `companions/moduli`. The earlier release replay of
`3e6eb48` in `/data/fnajman/paper60-release` is kept unchanged.

Included: Theorem 1.1 and Corollaries 1.2, 1.3, 3.4, 10.4 and 10.6 on the analytic curves, the
arithmetic Fourier fields and the marked rational curves; the marked moduli comparison
(`Weber.arithmetic_descent`, the forgetful morphisms); §3; Proposition 4.1; Lemmas 5.2–5.5;
Theorem 5.6; Proposition 6.10; Lemma 8.2 and its twelve applications, all with modularity;
Proposition 9.1.

Not included: the items of Codex's overview listed below, and any later supplementary work
(Formalizaztion 2), which goes into a later revision.

## Cold release replay of `f993d2f`

22–23 December 2026 · Claude Code (Claude Opus 5.5). `/data/fnajman/paper60-release-w3/driver.sh f993d2f`
cloned this branch at `f993d2f`, FLT at `6e837e75` (GitHub) and Paper 63 at `d545bab` afresh under
`/data/fnajman/paper60-release-w3` and rebuilt everything there in Lean 4.37.0-rc1. Only the Mathlib cache was
downloaded. The driver ran as the systemd user service `paper60-release-w3` with `MemoryMax=220G`, under
`flock .lake/claude-build.lock`. Logs and step times are in `/data/fnajman/paper60-release-w3/logs/`.

| Step | Time | Result |
|---|---|---|
| Clones, manifest check, Mathlib cache | 17:47–17:50 (2 min) | 4,986 files match `MANIFEST.sha256` |
| `verify` (main library and audit) | 17:50–23:09 (5 h 19 min) | 2,367 Paper 60 axiom reports |
| `replay` (FLT comparison, `replay.sh`) | 23:09–02:59 (3 h 50 min) | 7,149 FLT modules; 1,830 reports across 549 companion modules |
| `p63-build` (Paper 63) | 02:59–04:35 (1 h 36 min) | rc 0 |
| `verify-full` (gonality audit) | 04:35–04:37 (1 min) | 186 reports, 135 of them in `Audit` |
| `joint` (`replay-joint.sh`, through `Paper60Corollaries` and `Paper60Moduli`) | 04:37–09:16 (4 h 39 min) | Lake targets up to date; FLT slice: 7,335 modules staged, 911 with renames or patches, 1,501 built, 5,834 up to date; 1,177 companion modules built (04:56–09:14), 0 failed; 6,493 reports |
| `leanchecker -v` | 09:16–09:48 (33 min) | the eight certificate modules of the earlier release replay, then all 368 modules of `companions/moduli` (four at a time): no failures. The longest took 685 s (`L82Forms144Euler`). |

Every step returned 0. The whole replay took 16 h 0 min. The joint totals equal those of the last warm
replay of this commit (`run-w3.sh 5`: 1,177 companion modules, 6,493 reports). They include all 63 reports
of `Paper60Moduli`, 1,256 from the six family audits, 11 from `CorollaryAudit` and those of the fourteen
moduli audit files. Every report uses only `propext`, `Classical.choice` and `Quot.sound`.

The release is published on `main` of F-Najman/automorphisms_XDelta with the tag `lean-2026-12-23`. Its Lean
sources are those of `f993d2f`; only this record, the status pages, the top-level README, `LICENSE`
(Apache 2.0) and the manifest differ.

## Remaining

* Later supplementary mathematics (the session Formalizaztion 2, from 17:35: Table 2 and Lemma 10.3,
  the §§7–8 scan statistics, Remarks 8.1, 8.3 and 9.3; status in `~/paper60-work/remaining-math/STATUS.md`),
  in the next revision, `claude/paper60-integrate-w4`, with its own cold replay.
* The coverage items listed in Codex's overview (§§7–8 scan statistics, Remark 8.1 models,
  Remark 8.3 centralizers, Remark 9.3 at 3 and 7, Lemma 10.3 for general h, Table 2).
