# Paper 60 · X₀(60) and Table 1 index 29 (Opus)

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5; the data port
`Data`–`Sections` by a Claude Opus 5.5 subagent) · Lean, no Fable.

Task: `.lake/opus-x60-handoff.md` (Codex). Started from `ed49285`. All new files are in
`Paper60/OpusBases/X60/`, `certificates/opusbases/x60/` and this note.

## Results

| Declaration | Statement |
|---|---|
| `Paper60.OpusBases.X60.full60` ([Classification](../Paper60/OpusBases/X60/Classification.lean)) | `X0Batch.Full 60 7 24`: genus 7, exactly 24 analytic automorphisms, all modular |
| `Paper60.OpusBases.X60.table1_row29` ([Row29](../Paper60/OpusBases/X60/Row29.lean)) | Table 1 row 29 (genus 15, order 16, all modular), given only `∀ u, Commute u deck13` |
| `X60.field_bound` | `Nat.card (L60 ≃ₐ[ℂ] L60) ≤ 24` |
| `X60.card_le` ([Count](../Paper60/OpusBases/X60/Count.lean)) | any genus-7 function field with canonical coordinates satisfying the ten quadrics has `≤ 24` automorphisms |
| `X60.card_R_le` ([Stab](../Paper60/OpusBases/X60/Stab.lean)) | the projectively realized permutations of the twelve branch points form a group of order `≤ 12` |

`#print axioms` for `full60`, `field_bound` and `table1_row29`: `propext`, `Classical.choice`,
`Quot.sound`. The files contain no `sorry`, `axiom`, `native_decide` or `unsafe`.

## Method

Codex's route was to fix the vertex, identify the twelve branch points, find the 72 hypergraph
automorphisms and reject 60 of them. I replaced the last two steps with orbit–stabilizer on the
branch points:

* **Vertex.** The vertex is found from a minor certificate in degree 2 with fifteen minors, without
  Gröbner bases.
* **Branch points.** The twelve points are pinned down by a 32-leaf splitting tree of rank-two
  quadrics, checked exactly over `ℤ[√5][√−3]` by `decide`.
* **Stabilizer.** The stabilizer of one branch point is trivial. This uses the edge counts through
  that point (34 relations and 428 inverse certificates modulo a prime of norm 1009) and 71
  cross-ratio tests. The details are in
  [`certificates/opusbases/x60/README.md`](../certificates/opusbases/x60/README.md).

Kernel cost lesson: in `decide +kernel`, `∀ e ∈ l, P e` over long literal lists needs more than
80 GB, while `l.all (fun e => decide (P e)) = true` takes seconds. Determinants of 6×6 matrices in the
kernel cost about 0.6 s each, so independence is certified by inverse matrices instead.

## Checks

* `lake build Paper60.OpusBases.X60.All`: succeeds, no warnings in `X60/`.
* `lake env leanchecker -v` on all 18 modules (`KRing Alg Points Realize HyperData StabData Hyper
  Stab QuadC Count Data RankData Forms Poles Sections Classification Row29 All`): exit 0
  (`.lake/opus-x60/leanchecker_summary*.txt`).
* Generators `forms.py`, `points.sage`, `hyper.sage` reproduce `Data`, `RankData`, `Points`,
  `HyperData`, `StabData` byte for byte (SHA-256).

## Consumable by the integrator

Import `Paper60.OpusBases.X60.All`.

* §8(a): `to_fourier 60 7 24 … OpusBases.X60.full60` in `CheckX0Bases`; zero-based index 23 of
  `section8aLevels`, one more entry in `fullIndices`.
* Table 1 index 29: `OpusBases.X60.table1_row29 table1_row29_central` (centrality from the FLT
  companion `CheckOpusFourHecke.lean`).
* The two level-60 Hecke tests at 7 remain with the trace team, as the handoff says.
* I have not written or replayed these companion lines, nor touched `Paper60.lean`, `Audit.lean`,
  the manifest or any shared file.

## Open assumptions

None for `full60`. `table1_row29` keeps the centrality hypothesis, which is proved in the companion
but not in this project.
