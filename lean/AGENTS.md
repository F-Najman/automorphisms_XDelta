# Paper 60 contributor instructions

Read the [current handoff](HANDOFF.md), `STATUS.md` and the target's Lean statement before choosing a task. Run from this `lean/` directory. The repo's root README points to the underlying paper data. Keep proof and computational certificate inputs together.

For parallel work, take one bounded target in a dedicated branch or worktree. Assign public `Paper60.lean`, `Audit.lean`, and shared FLT patch edits to the integrator. These file groups can be assigned independently.

| Assignment | Suggested file scope |
| --- | --- |
| Remark 9.3 | The [analytic theorem](Paper60/Yang37Exact.lean) is complete. Coordinate algebraic Jacobian comparisons with the Ogg project. |
| Geometric comparisons | Start with [the proof map](notes/2026-12-15-geometric-hecke.md). Use `fourierAutEquiv` and `fourierForget_commutes_iff` in the FLT companion. Reuse [the completed row 16](companions/ogg-port/CheckRow16.lean) for a diamond separated by Frobenius. For a deck involution use [the general Tate realization](companions/ogg-port/CheckDiamondRealization.lean). Rows 20–23 and 33–34 are complete. Row 37 needs the [X₀(96) base bound](Paper60/X0Aut/Level96.lean). |
| Good reduction | Reuse [the models, injectivity and Picard faithfulness](notes/2026-12-15-specialization.md). Frobenius commutation at 127 is proved for both level-63 curves. For another row, isolate its Hecke relations and certify any needed finite enumeration. |
| Primitive irreducibility and twists | [Squarefree X₀](companions/ogg-port/CheckTwoFormTwistSectionThree.lean) is checked through cyclotomic descent and the analytic Hecke identity. For every nebentypus and p away from N reuse [ordinary irreducibility](companions/ogg-port/CheckNebentypusIrreducibility.lean). Target [the real-twist exclusion or the intersection formula](notes/2026-12-16-hecke-geometry.md#next-independent-proofs). |
| Residual X₀ trace certificates | Done: `finalX0 = []`, `numericalAbove200_complete` and the [geometric gonality or trace alternative](companions/gonality/SectionSeven.lean) ([Brandt coverage](Paper60/SectionSeven/Brandt/Coverage.lean), [generators](scripts/brandt)) |
| CM newforms | [Propositions 6.1 and 6.3](notes/2026-12-15-ordinary.md) are complete in the FLT companion. Reuse [CheckRibetComplete](companions/ogg-port/CheckRibetComplete.lean) for the general CM estimate outside the 58 levels. Distinguish the remaining Jacobian comparison and the §8 cases. |
| Levels 32 and 40, rows 10 and 17 | [Level 32](certificates/row32/README.md) and [level 40](certificates/row40/README.md) have full analytic order 32. See the [remaining indices](STATUS.md#table-1-after-the-level-45-48-and-72-proofs). |
| §8(a) and rows 29, 32 and 38 | Reuse the [37 ordinary rows](Paper60/X0Batch/README.md) and [arithmetic covers](companions/ogg-port/CheckX0Covers.lean). The full orders at 64, 128 and 144 are proved. At 69 use [the cusp tests](companions/ogg-port/CheckOpusFourRemaining.lean). At 60 and 120 [descent is proved](companions/ogg-port/CheckOpusFourHecke.lean), so target base modularity. |
| Level 33, row 11 | [Analytic classification](certificates/row33/README.md) is complete. Reuse the canonical action and the level-30 and level-33 net computations for other genus-five rows. |
| X₁(30) and row 8 | [Analytic classification and lift counts](certificates/row30/README.md) are complete. Reuse [canonical_action](Paper60/Row30/Canonical.lean) when testing other genus-five rows. |

Check the exact field, subgroup, operators and normalization on the targeted declaration. In particular, the native FLT diamond index differs by inversion from the positive geometric diamond in the descent argument. A checked conditional theorem keeps its hypotheses visible in the status page.

Build the changed main module with `lake build Paper60.<module>`. For the FLT companion follow `companions/ogg-port/README.md`. Report the actual declaration, unresolved hypotheses, replay command, and `#print axioms` output. The integrator runs the main and relevant companion audits before advertising new endpoints.
