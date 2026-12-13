# Handoff: Claude's paper-60 Lean work (2026-12-12)

Written at the end of the session (usage limit). Nothing here is pushed. Everything is in local git branches of the
clone of F-Najman/automorphisms_XDelta (`~/automorphisms_XDelta_release`, which tracks GitHub).

## Branches and worktrees

| Branch | Worktree | Base | Content |
|---|---|---|---|
| `claude/paper60-corollaries` | `~/automorphisms_XDelta_claude` | Codex's `origin/codex/paper60-arithmetic-oldforms` (merged up to 3ad0551, merge 3fa18bf) | `lean/Paper60/ClaudeWork/`: corollaries (below), audit file `ClaudeWork/Audit.lean` (24 endpoints) |
| `claude/paper60-x20` | `~/automorphisms_XDelta_x20` | 3ad0551 (Codex's last commit) | X₁(20), X_{±1,±8}(21), `NearHurwitzWork/` (Table 1 rows), notes |
| `claude/paper60` | (none) | e833364 + rank-two | obsolete local merge of the two Codex branches; can be deleted |

GitHub: `main` = 1f71f6b (Codex's public release, 426 audited declarations); `codex/paper60-rank-two` = e8f2d64;
`codex/paper60-arithmetic-oldforms` = 3ad0551 (Codex's last commit; Codex has stopped working). Neither Claude branch
has been merged into a Codex branch or `main`.

`~/paper60_lean` (git copy of Codex's project of 2 Dec, with Claude's Prop. 9.1 work up to 610222e and Codex's
unpublished scratch of 5–10 Dec) is superseded: its useful content is on GitHub `main`.

## What is proved (compact analytic curves; every endpoint checked by the orchestrator with `#print axioms`:
## only propext, Classical.choice, Quot.sound)

`claude/paper60-corollaries`, `lean/Paper60/ClaudeWork/`:
- `DescentModular`: `isModular_iff_of_descends` (u over ū ⇒ u modular ⇔ ū modular; no normality needed),
  `lemma_8_2_conclusion` (last step of Lemma 8.2).
- `CorollaryX1`, `CorollaryX1Levels`: `card_modularAut_X1` (2^ω(N)·φ(N)/2 for N ≥ 3, N ≠ 4), `corollary_1_2`
  (conditional on `AnalyticClassification`), `corollary_1_2_at_13/16/18` (unconditional), `corollary_1_3`.
- `DescentCorollaries`: `corollary_1_2_descends` (automorphisms of X₁(N) descend to X₀(N)), `remark_9_2`,
  `remark_9_2_at_63/108`, `projective_normalizer_pmOne_le_top`.
- `Corollary105`: Corollary 10.5 (`modular_descends_of_hDelta`, `card_modularAut_of_hDelta`, `corollary_10_5`,
  `_of_not_dvd` versions, `projective_normalizer_le_top_iff`).

`claude/paper60-x20`, `lean/Paper60/`:
- `X20ModelWork/{CyclicCover,Canonical,FieldAutomorphisms,AutomorphismBound,Classification}.lean`: X₁(20) has
  exactly 16 automorphisms, all modular; `result_for_level` at level 20 (Codex's unfinished task; Kummer model
  w⁴ = 8s³ − 8s² + 1, hyperflexes characterised by ℓ(4Q) ≥ 3, orbit–stabilizer). `HANDOFF.md` there: done.
- `X21HyperellipticWork/`: X_{±1,±8}(21) with the paper's octic model (Codex had already proved the curve as
  Table 1 row 0 in `NextCountsWork/L21*`).
- `NearHurwitzWork/`: `Gap.three_of_branch` (n > 12(g−1) ⇒ triangle quotient), `GapChecks`, `GapChecks2`,
  `Exclude.card_ne_of_fixed`; Table 1 rows 36 (X_Δ(75)), 39 (X_Δ(128), `Row39Full`: conjugacy/centralizer,
  `Row39Orbit` generic, `Row39Group` Mathlib-only), 40 (X_Δ(144)), 41 (X_Δ(192)): genus, #Aut = M, all modular.
  Rows 6, 10, 16, 17, 20, 27, 37: genus and #Aut in an explicit finite set (`Level28/32/40a/40b/45/54/96.lean`).
  Rows 10 and 17 by the row-39 method: see `NearHurwitzWork/ROW10_HANDOFF.md` (written by the last worker; it may
  contain new uncommitted `Row10*`/`Row17*` files — check `git status` and commit only files that compile).
- Inventory of §8: `lean/notes/2026-12-12-section8-inventory.md` (which Table 1 rows and X₁(N) are done, open,
  partial; candidate group orders per row).

Not integrated: none of the new modules is imported by `lean/Paper60.lean` or listed in `lean/Audit.lean`, and
`lean/STATUS.md` is not updated (its "In progress" still names X₁(20)). The full `verify.sh` has not been run on
either branch (a full build with 8 threads exceeded a 200 GB cap; use `LEAN_NUM_THREADS=4` or fewer and a cap).

## Paper (Hexagon 2611.00443v1, working copy `~/overleaf_automorphisms_X1`, revision 395e542)

The session "Automorphisms of X_Delta(N) paper" drafted, uncommitted: Remark 8.3 (`rem:hurwitz`, ten curves whose
automorphism groups follow from Hurwitz/gap/fixed-point/conjugacy arguments), a simpler last step of Lemma 8.2
(also used in Remark 9.2), and a paragraph after Proposition 9.1 on the Lean proof (citing GitHub main 1f71f6b).
Checks: `~/automorphisms_X1/code/check_hurwitz_remark.py`, note `~/automorphisms_X1/notes/2026-12-12-hurwitz-remark-edits.md`.
Waiting for Filip: review of the diff; adding the check script to the code repository and updating `\reporev`
(a push); whether to publish the Claude branches (then the paper may say "formalized" for 75, 128, 144, 192 and
the Lemma 8.2 step; until then only for what is on `main`).

## Next steps (in order of value)

1. Filip's decisions above (paper diff; pushes).
2. Integration on one branch: merge `claude/paper60-corollaries` into `claude/paper60-x20` (or both into a new
   branch from 3ad0551), add the new modules to `Paper60.lean` and their endpoints to `Audit.lean`, update
   `STATUS.md` and remove its "In progress" entry, run `bash verify.sh` with `LEAN_NUM_THREADS=4` under a capped
   `systemd-run` scope, then push with Filip's approval.
3. A Fable 5.2 statement review (blind and adversarial; agent type `fable-5-2`) of the new corollary and level
   statements before publishing.
4. §8: rows 10, 17 (see ROW10_HANDOFF), then the other partial rows; X₁(21), X₁(22), X₁(24), X₁(30) and the
   21 rows with generic cases need new ideas (explicit models or group theory).

## Working rules learned today

- Fable means Fable 5.2: use the agent type `fable-5-2` (`~/.claude/agents/fable-5-2.md`), not the `fable` alias,
  and check `"model":"claude-fable-5-2"` in the first transcript (`~/.claude/CLAUDE.md`).
- `.lake/packages/TauCeti` in these worktrees is a symlink into Codex's replay checkout
  (`~/Documents/Codex/2026-11-29/i-want-to-be-doing-formalizations/work/replay`): building a Tau Ceti module that is
  not yet compiled writes there (it happened once, 09:09 today: five modules). Give a new worktree a private Tau Ceti
  copy, or build only Paper60 modules whose Tau Ceti imports are already compiled.
- Builds: `flock .lake/claude-build.lock systemd-run --user --scope -p MemoryMax=150G -p MemorySwapMax=0 env
  LEAN_NUM_THREADS=4 lake build Paper60.<Module>`; never a plain full `lake build` with default parallelism.
- Commits authored by Filip Najman only, no attribution lines; push only with Filip's OK.
