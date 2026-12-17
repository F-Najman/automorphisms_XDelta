# Paper 60 handoff to Opus — X₀(60) and Table 1 index 29

For a fresh GitHub checkout, start a separate topic branch from
`origin/codex/paper60-intersection-conductor` and work from its `lean/`
directory. Follow the [build instructions](../README.md#build-and-audit).
The local paths and caches below apply only to the existing Mordell setup.

Work autonomously in `/home/fnajman/automorphisms_XDelta_hecke127/lean` on
Mordell. Read CLAUDE.md and AGENTS.md. At handoff this checkout was clean
at `ed4928503ad2` on `claude/paper60-x81`. The integrator has everything
through that commit. Check for subsequent work, preserve it and continue
in this checkout. Level 81 is done.

## Goal

Prove `Paper60.OpusBases.X60.full60 : Paper60.X0Batch.Full 60 7 24` in
`Paper60/OpusBases/X60/Classification.lean`. This requires genus 7, full
analytic automorphism order 24 and modularity of every automorphism.
The key missing step is the upper bound 24 on the actual curve.

Read `Paper60/X0Batch/Starter.lean` for Full. Reuse X0Batch.genus60 in
Genera.lean and X0Batch.modular60 in Modular.lean. The latter counts only
modular automorphisms. Inspect `Paper60/OpusBases/G60.lean`, X60T.lean and
X56/Classification.lean. Reuse the X56 forms, sections, completeness,
kernel and finite group arguments wherever the hypotheses match.

## Queue

Read the level-60 sections of `notes/opus-after56.md` and
`certificates/opusbases/after56/README.md`. The Sage experiments
x60_vertex.sage and x60_branch.sage in that directory give the following
route. Verify the coordinates in the actual basis before generating large
certificates. Each step needs Lean verification.

1. Establish the canonical action and the ten-dimensional space of quadrics
   in seven variables. Prove the identities by checked expansions with an
   adequate bound. Prove completeness or an intrinsic characterization
   so arbitrary automorphisms preserve the space.
2. Prove that the unique projective point where at least six independent
   quadrics are singular is represented by (2,0,1,0,−1,0,1). The expected
   singular subspace there has dimension nine. Turn the minor calculation
   into checked polynomial identities covering every projective chart.
3. Identify the involution w₁₅ and the invariant hyperplane. Bound the
   kernel of the projective action there by two. Identify the branch
   intersection with the twelve points over ℚ(√−3,√5), exclude any further
   points and prove the pointwise projective stabilizer trivial.
4. Bound the image by 12. The experiment finds 68 dependent six-subsets,
   72 permutations preserving the incidence data and 60 failures of
   projectivity. Certify the upper bound without enumerating all of S₁₂
   if possible. If a geometric step stalls, continue with this independent
   finite calculation and state the exact hypotheses.
5. Combine image and kernel bounds. Close full60 with the modular count.
   Then specialize `Paper60.OpusBases.After56.table1_row29_of_full60` in a
   new module. The integrator can supply the centrality premise from
   `Paper60.table1_row29_central` in the joint project's CheckOpusFourHecke.lean.
   Row 29 has genus 15 and order 16. Leave the two level-60 Hecke tests at
   7 to the trace team.

## Ownership and delivery

Own new files only in `Paper60/OpusBases/X60/`,
`certificates/opusbases/x60/` and `notes/opus-x60-results.md`.
Leave shared imports, audit files, companion modules, global scripts,
earlier sources and all level-63 tasks untouched. No dependency updates,
merges or pushes.

Build each new module with `lake build Paper60.OpusBases.X60.<Module>`.
Run `lake env leanchecker -v Paper60.OpusBases.X60.<Module>` and
`#print axioms` on the endpoints. Accept only propext, Classical.choice
and Quot.sound. No admissions, new axioms or native decision shortcuts.
Commit only your files locally. Return the commit IDs, theorem names,
imports, audit lines, replay commands and any open assumptions. If blocked,
deliver the strongest checked lemmas and identify the first missing step.
