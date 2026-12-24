# The bounded scan of §§7–8, the CM bounds of §7 and the trace example at N = 25 (23 December 2026)

This revision adds 394 modules to [companions/moduli](../companions/moduli) on the branch
`claude/paper60-integrate-w5`. It builds on `claude/paper60-integrate-w4` at `894ef7c`
([note](2026-12-22-remaining-mathematics.md)) and changes nothing that the release `lean-2026-12-23` or w4 proves. None
of it is needed for Theorem 1.1: the classification of §8 treats the 87 curves that the scan leaves.

## Source

The modules come from the package `~/paper60-work/scan-followup` (FINAL.md sha256 `4b9afe38122bffe6…`,
`integrated/SHA256SUMS` sha256 `8849f016befe90d3…`). The session "Formalizaztion 2" (Claude Opus 5.5) coordinated
three Claude Opus 5.5 workers on 23 December, 08:25–11:55. The queue was Codex's (`Paper60-Final-Audit`, "Codex Paper 60
queue"). The workers checked the statements against the manuscript `~/overleaf_automorphisms_X1/main.tex` at
`fd7834f`. The package was built against Codex's prepared libraries and the `RM*` modules of w4, not against the joint
objects of this repository.

`/data/fnajman/paper60-w3/integrate-sf.sh` checked the package's `SHA256SUMS`, checked that no module name occurs in
`companions/moduli`, `ogg-port` or `gonality`, and copied the 394 modules of `integrated/MODULES` unchanged. All 394 are
byte-identical to the package. `Paper60Moduli` imports the sink `SFAll`. The modules add 47 generated declarations to
the library namespace `Paper60.OggPort.Scan.Eisen`, all prefixed `sf` (`sfPeriods{N}`, `sfFibers{N}`,
`sfInvariantTwo`); none clashes.

[SFEndpoints](../companions/moduli/audit/SFEndpoints.lean) collects the 251 distinct `#print axioms` lines of the 394
modules, with fully qualified names.

## Results

The line numbers refer to `fd7834f`; they hold at `8e9c5d6`.

| Item | Declarations | Status |
|---|---|---|
| The scan of §§7–8 on the printed 87 curves (ll. 517, 574–585) | `Paper60.SFScan.scan_fails_all`, `allCertified_shape`, `allCertified_sub_printed`, `uncertified_length`; `ScanOK` in `SFScanDef` | Proved for 79 of the 87: `¬ ScanOK N Δ`, where `ScanOK` is the scan of `code/xdelta.m` with ℓ ≤ 37 and q ≤ 60 (conditions C1, a), b) and c) as in lines 13–69 of the script). X₀(N): 36 of 37; X₁(N): 8 of 8; Table 1: 35 of 42. Exact traces S_ℓ come from certified spanning families of S₂(Γ_Δ(N)) and Hecke matrices checked at pivot degrees; every value equals Magma's. |
| The CM bounds of l. 533 | `Paper60.SFCM.cm_X0_6912_le_236`, `cm_4608_a_le_392`, `cm_4608_b_le_428`, `cm_4608_l533` | Proved as printed: g_cm(X₀(6912)) ≤ 236 (g = 1081), and ≤ 392 for ⟨−1, 1787, 2303⟩ and ≤ 428 for ⟨−1, 5, 2303⟩ at 4608 (index 2, genus 1409). g_cm is the dimension of `SectionSeven.cmSubspaceDelta`. The proof counts Hecke characters and differs from the paper's. Also `cm_4608_index_two_le_428` for every index-2 Δ ∋ −1. |
| The trace example at N = 25 (l. 517) | `Paper60.SFTrace25.trace_example_25`, `_pm`, `_both`, `_orbit`, `_fieldTrace`, `_scan`, `scan_trace_25`, `fullTrace_25` | Proved as printed: for χ of order 5, dim S₂(25, χ) = 1 and the trace of ⟨2⟩⁻¹T₂² is (3 ∓ √5)/2 according to χ(2); both values occur, and the trace from ℚ(χ) to ℚ is 6. |

## Not proved

1. The scan for 8 printed curves: X₀(144), and the Table 1 curves at 144, 69, 120, 192 and 72 of index 2 and at 72
   and 75 of index 4. The package's FINAL.md gives what each needs (a split of `SFScanX0L144Data`, which needs
   33 GB; exact traces on X₀(N) at 69, 120 and 192; trace bounds on a partial W_χ at 72; exact traces in ℚ(i) at 75).
2. `¬ ScanOK` says that this bounded search finds no witness. Proposition 4.1 is proved impossible only for the five
   exceptional curves (`RMScanExceptional.not_prop41_of_exceptional`).
3. That 236, 392 and 428 are the exact CM dimensions is checked only in Sage; the manuscript claims the upper bounds.

## Checks

* `run-w5.sh 10` (11:51–13:53; two workers, 64 GB cap, alongside the cold replay of w4): the companion stage built the
  394 modules and `Paper60Moduli` (395 built, 1,225 up to date, 0 failed; the FLT slice 7,335 up to date). Each
  module's log has as many reports as the module has `#print axioms` lines (276 in all). All 7,079 axiom reports use
  only `propext`, `Classical.choice` and `Quot.sound`.
* `run-w5.sh 11` (13:54–13:56) with `audit/SFEndpoints.lean`: nothing rebuilt; 251 reports verified there; 7,330 in
  all, all standard.
* `leanchecker -v` (13:56–15:38, three at a time under a 96 GB cap, `/data/fnajman/paper60-w3/logs/leanchecker-sf/`)
  passed on the 394 modules and `Paper60Moduli`. The longest took 1,534 s (`SFScanS2X0L108Data`). `SFEndpoints` has no
  object to replay.
* The 394 sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
  `ofReduceBool`, `mkConst` or `_private`.

## Cold release replay of `f289768`

23–24 December 2026 · Claude Code (Claude Opus 5.5). `/data/fnajman/paper60-release-w5/driver.sh f289768`
cloned this branch at `f289768`, FLT at `6e837e75` (GitHub) and Paper 63 at `d545bab` afresh under
`/data/fnajman/paper60-release-w5` and rebuilt everything there in Lean 4.37.0-rc1. Only the Mathlib cache was
downloaded. The driver ran as the systemd user service `paper60-release-w5` with `MemoryMax=220G`, under
`flock .lake/claude-build.lock`. Logs and step times are in `/data/fnajman/paper60-release-w5/logs/`. This replay
also covers w4: the replay of `f02b8e8` was stopped on 23 December after its `verify` step had passed.

| Step | Time | Result |
|---|---|---|
| Clones, manifest check, Mathlib cache | 15:39–15:42 (3 min) | 5,436 files match `MANIFEST.sha256` |
| `verify` (main library and audit) | 15:42–21:01 (5 h 19 min) | 2,367 Paper 60 axiom reports |
| `replay` (FLT comparison, `replay.sh`) | 21:01–00:59 (3 h 58 min) | 7,149 FLT modules; 1,830 reports across 549 companion modules |
| `p63-build` (Paper 63) | 00:59–02:35 (1 h 36 min) | rc 0 |
| `verify-full` (gonality audit) | 02:35–02:36 (1 min) | 186 reports, 135 of them in `Audit` |
| `joint` (`replay-joint.sh`, through `Paper60Corollaries` and `Paper60Moduli`) | 02:36–09:55 (7 h 19 min) | FLT slice: 7,335 modules staged, 911 with renames or patches, 1,501 built, 5,834 up to date; 1,620 companion modules built (03:02–09:53), 0 failed; 7,330 reports, 110 of them in `RMEndpoints` and 251 in `SFEndpoints` |
| `leanchecker -v` | 09:55–11:58 (2 h 3 min) | the eight certificate modules of the earlier release replays, then all 811 modules of `companions/moduli` (four at a time): no failures. The longest took 1,560 s (`SFScanS2X0L108Data`). |

Every step returned 0. The whole replay took 20 h 19 min. The joint totals equal those of the last warm replay
of this commit (`run-w5.sh 11`: 7,330 reports). Every report uses only `propext`, `Classical.choice` and
`Quot.sound`.

The release is published on `main` of F-Najman/automorphisms_XDelta with the tag `lean-2026-12-24`. Its Lean
sources are those of `f289768`; only this record, the status pages, the READMEs and the manifest differ.

## Remaining

* The gaps listed above.
