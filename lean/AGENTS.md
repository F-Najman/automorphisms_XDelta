# Paper 60 contributor instructions

Read `STATUS.md` and the target's Lean statement before choosing a task. Run from this `lean/` directory. The repo's root README points to the underlying paper data. Keep proof and computational certificate inputs together.

For parallel work, take one bounded target in a dedicated branch or worktree. Assign public `Paper60.lean`, `Audit.lean`, and shared FLT patch edits to the integrator. These proposed file groups allow the first three assignments to proceed independently.

| Assignment | Suggested file scope |
| --- | --- |
| Primitive irreducibility and twists | `companions/ogg-port/CheckPrimitive*.lean` |
| Residual X₀ trace certificates | New level files under `Paper60/SectionSeven/`, using `openX0` from `ResidualCoverage.lean` |
| CM newforms | Use [the existing count](notes/2026-12-13-ribet-count.md). Work on `RibetModulus` or `ThetaGoodPrimes` in a new module under `Paper60/CMBridgeWork/`. |

Check the exact field, subgroup, operators and normalization on the targeted declaration. In particular, the native FLT diamond index differs by inversion from the positive geometric diamond in the descent argument. A checked conditional theorem keeps its hypotheses visible in the status page.

Build the changed main module with `lake build Paper60.<module>`. For the FLT companion follow `companions/ogg-port/README.md`. Report the actual declaration, unresolved hypotheses, replay command, and `#print axioms` output. The integrator runs the main and relevant companion audits before advertising new endpoints.
