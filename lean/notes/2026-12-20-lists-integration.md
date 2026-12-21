# Shared order registrations, recount and the joint replay through the corollaries

20–21 December 2026 · branch `claude/paper60-lists` at `deefa7c`, fast-forwarded into
`claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5).

This carries out Claude's part of Codex's division of work (`Paper60-work-split.md`, 20 December):
the shared lists, the recount, `Scan.remainingOrders = []`, the unconditional endpoint, the build
driver and the joint replay. Nothing is pushed.

## Registrations

* `CheckSectionEightOrdinary`: `X0Batch.fullIndices` is now `{0, …, 36}`, all 37 ordinary levels
  of §8(a). The six new levels 34, 43, 57, 80, 98 and 100 come from new theorems
  `X0_N_fourier_full_aut` in `CheckX0Bases`, from `OpusBases.XN.fullN`. Level 96 uses
  `Paper60.X0_96_fourier_full_aut` (`Grid96Orders`), level 128
  `OpusFour.X0_128_fourier_full_aut`, and 37, 63 and 108 `five_counts`.
* `CheckTableOneGeometric`: `TableOne.provedRows` is now `{0, …, 41}`, all 42 rows. The new rows
  are 3, 4, 5, 9, 12 and 27 (`OpusBases.T1Rk.table1_rowk_full_aut`), 19 and 32 (`OpusFour`), 29
  (`table1_row29_genus_full_aut_of_base` applied to `OpusBases.X60.full60`), 37 and 38.
* `CheckOpusFourBounds`: every Table 1 bound list is the singleton of the full order (42 rows).
  `CheckSectionEightCoverage` now accounts for 37 + 8 + 42 = 87 entries.
* `Scan.remainingOrders_eq_nil : remainingOrders = []` (`SectionEightOrders`), from the fourth
  conjunct of `order_partition`.
* `Corollaries.classification` (`certificates/eighttrace/inert/CorollaryOrderInputs.lean`) is now
  `analyticTheorem11_of_empty_orders Scan.remainingOrders_eq_nil`. Codex's local registration of
  the 23 entries is gone. `Corollaries.arithmetic ι` is `(fourierTheorem11_iff ι).mpr
  classification`.

`certificates/eightpairs/orders.py` reads both index sets with a one-line regex, so each set stays
on one line. `open-jobs.csv` was regenerated with it (67 pairs: 41 traces, 21 by inclusion, 4 by
level transfer and 1 norm difference).

## Recount

The numbers agree with Codex's `Paper60Recount.lean`.

| Quantity | Before | Now |
|---|---:|---:|
| matched nonexceptional pairs (`order_partition`) | 59 | 82 |
| `remainingOrders` | 23 | 0 |
| `afterOrders` | 107 | 84 |
| `exceptional_and_open_count` | 112 | 89 |
| `both_count_after_orders` lower bound | 1337 | 1360 |
| `afterEisen` | 90 | 67 |
| distinct levels after Eisenstein | 36 | 27 |
| `exceptional_and_eisen_count` | 95 | 72 |
| `both_count_after_eisen` lower bound | 1354 | 1377 |

The scan-only figures 154 and 1295 are unchanged.

## Build driver

* `companions/ogg-port/audit.py`, and the TauCeti and FLT-root collection in `replay.sh`, read
  every `*.lean` in `companions/ogg-port`, not only `Check*.lean`. `Grid96Orders`, the only
  other module, was previously never compiled by the audit.
* `companions/gonality/verify-full.py` was rewritten.
  * It builds the import graph from the sources: gonality alone, or ogg-port and gonality with
    `--joint`. It compiles in dependency order with `-j` workers.
  * `--work DIR` keeps the objects and reuses a module whose object is newer than its source and
    its local imports.
  * `--corollaries` adds the six trace families under `certificates/eighttrace`, builds through
    `Paper60Corollaries`, and then runs the six family `Endpoints.lean` audits and
    `replay/CorollaryAudit.lean`.
  * Every axiom report printed by any module is checked. The expected `#print axioms` lines of
    the first target and of each audit file must all be present.
* `replay-joint.sh` collects the TauCeti and Paper60 lake targets from the family sources too. It
  calls `verify-full.py --corollaries`, with `PAPER60_JOINT_JOBS` and `PAPER60_JOINT_WORK`.

## Checks

All runs were on Mordell, in Lean 4.37.0-rc1, under `flock .lake/claude-build.lock` and a
`systemd-run` scope with `MemoryMax=220G`. The FLT checkout `~/paper60-work/flt` is a copy of the
cold replay's FLT checkout. Paper 63 is the cold replay's `formalization_papers/gonality-density`.

| Run | Revision | Time | Result |
|---|---|---|---|
| Companion audit (`replay.sh`), baseline | `45a0d57` | 2 h 36 min | 1,820 reports across 548 modules |
| Six edited list modules against the baseline objects | working tree | 3 min | all compile, standard axioms |
| Companion audit (`replay.sh`) | `deefa7c` | 2 h 29 min | 1,830 reports across 549 modules |
| Joint replay with `--corollaries`, `-j 3` | `deefa7c` | 3 h 59 min | 4,087 reports, all standard |

The joint run rebuilt 131 of the 7,149 modules of the joint FLT slice and compiled all 803
companion modules from scratch (`803 built, 0 up to date`). Its reports break down as follows:

* `SectionSevenModularity`: 126 reports.
* Family audits: 128 (`level63work`), 258 (`mixed`), 376 (`three`), 212 (`five`), 49 (`seven`)
  and 233 (`inert`). The total is 1,256, as in Codex's handoff.
* `CorollaryAudit`: 11 reports. They cover `Corollaries.classification`,
  `Corollaries.arithmetic`, `corollary12`, `corollary13`, `corollary34`, `corollary104`,
  `corollary106`, `corollary12_analytic_complete`, `remark92_fourier` and the two genus
  criteria for X₁(N).

Each report uses only `propext`, `Classical.choice` and `Quot.sound`. This includes
`Scan.remainingOrders_eq_nil`, `Scan.order_partition`, `Scan.both_count_after_orders` and
`Scan.both_count_after_eisen`.

Logs are in `~/paper60-work/logs/{replay-head,replay-lists,joint-lists}.log`, and the step times
are in `steps.txt`. The driver is `~/paper60-work/run-lists.sh`. The joint objects (1.5 GB) are
kept in `~/paper60-work/joint-work`. This was not a cold replay: the Paper60 library, TauCeti and
the FLT slices were reused from the cold replay of `4342963` and from the integration checkout.

## Cold release replay of `3e6eb48`

21 December 2026 · Claude Code (Claude Opus 5.5). The driver
`/data/fnajman/paper60-release/driver.sh` cloned Paper 60 at `3e6eb48`, the FLT comparison and
Paper 63 afresh under `/data/fnajman/paper60-release` and rebuilt everything there in Lean
4.37.0-rc1. Only the Mathlib cache was downloaded. The driver ran under
`flock .lake/claude-build.lock` and a `systemd-run` scope with `MemoryMax=220G`. Logs and step
times are in `/data/fnajman/paper60-release/logs/`.

| Step | Time | Result |
|---|---|---|
| Clones and manifest check | 2 min | 4,601 files match `MANIFEST.sha256` |
| `verify` (main library and audit) | 5 h 23 min | 2,367 Paper 60 axiom reports |
| `replay` (FLT comparison, `replay.sh`) | 3 h 48 min | 7,149 FLT modules; 1,830 reports across 549 companion modules |
| `p63-build` (Paper 63) | 1 h 51 min | rc 0 |
| `verify-full` (gonality audit) | 1 min | 186 reports, 135 of them in `Audit` |
| `joint` (`replay-joint.sh`, through the corollaries) | 4 h 29 min | FLT slice 1,315 built, 5,834 up to date; 803 companion modules built; 4,087 reports |
| `leanchecker -v` | 3 min | 8 modules replayed: `SectionEightFiveMulti72`, `SectionEightFive72AResult`, `SectionEightFive72BResult`, `JointFive`, `PrimeFive`, `SectionEightCompleteTraces`, `CorollaryOrderInputs`, `Paper60Corollaries` |

Every step returned 0. The joint totals equal those of the warm run above. They are 126
reports from `SectionSevenModularity`, 1,256 from the six family audits (128, 258, 376, 212,
49 and 233), 11 from `CorollaryAudit`, and the rest from the module builds. Every report uses
only `propext`, `Classical.choice` and `Quot.sound`. The whole replay took 15 h 38 min.

## Reference check against `71261d1`

See [the reference check](2026-12-20-reference-check.md). Theorem 1.1, Corollaries 1.2, 1.3,
3.4, 10.4 and 10.6, Proposition 9.1, Remarks 9.2 and 9.3, both table sizes (42 and 28) and both
§8 lists (37 and 8) match the manuscript. The fixes listed here went into `3e6eb48`, before
the cold replay. The last item remains open.

* Table 1 indices 34 and 35 of `vendor/normalizer-lean/NormalizerDelta/Table1.lean` are printed
  rows 35 and 34 (72⟨47⟩ of order 96 and 72⟨47, 37⟩ of order 192). The data agree. Record the
  mapping in the status pages and leave the vendored library unchanged.
* Docstrings cite results by stale numbers.
  * "Theorem 5.7" does not exist; cite `lem:orbifold` (Lemma 5.1) or `thm:criterion`
    (Theorem 5.6).
  * "Lemma 5.6 (lem:elliptic)" is now Lemma 5.5.
  * The old §10 numbers: `Corollary105` formalizes Corollary 10.4, "Theorem 10.6" is now 10.5
    and "Remark 10.8" is now 10.7.
  * Lemmas 5.1, 5.2 and 5.4 of earlier revisions, cited in `HeckeIteration.lean` and some
    `IndependentWork` files, no longer exist.
* `README.md` and `HANDOFF.md` still name manuscript revision `395e542`.
* Corollary 3.4 assumes the CM bound on the cusp space and is stated on the Fourier model, while
  the manuscript uses the CM part of the Jacobian. Their equivalence is UNVERIFIED in Lean. It
  belongs to the marked-moduli comparison (phase 2).
