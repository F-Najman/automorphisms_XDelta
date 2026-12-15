# Paper 60 contributor instructions

Read the [current handoff](HANDOFF.md), `STATUS.md` and the target's Lean statement before choosing a task. Run from this `lean/` directory. The repo's root README points to the underlying paper data. Keep proof and computational certificate inputs together.

For parallel work, take one bounded target in a dedicated branch or worktree. Assign public `Paper60.lean`, `Audit.lean`, and shared FLT patch edits to the integrator. These file groups can be assigned independently.

| Assignment | Suggested file scope |
| --- | --- |
| Remark 9.3 | The [analytic theorem](Paper60/Yang37Exact.lean) is complete. Coordinate algebraic Jacobian comparisons with the Ogg project. |
| Primitive irreducibility and twists | `companions/ogg-port/CheckPrimitive*.lean` |
| Residual X₀ trace certificates | New level files under `Paper60/SectionSeven/`, using `outstandingX0` from `ExtraCoverage.lean` and the [generators](certificates/extra/README.md) |
| CM newforms | Use the [proof map](notes/2026-12-13-cm-restriction.md). Work independently on `ThetaTransformationLaw` under `Paper60/CMBridgeWork/` or `Ribet.Reciprocity` under `companions/ogg-port/`. |
| X₁(30) | [Descent](Paper60/SectionEight/ThirtyDescent.lean) is proved. The remaining orders need information about the particular curves ([note](notes/2026-12-15-x1-30-descent.md)). Start with [the two descent images](Paper60/SectionEight/ThirtyImages.lean) and [the compatible orders on both curves](Paper60/SectionEight/ThirtyMiddleOrders.lean). The [level 22](Paper60/SectionEight/DiamondClassification.lean) and [level 24](Paper60/SectionEight/Central48Classification.lean) classifications are complete. |

Check the exact field, subgroup, operators and normalization on the targeted declaration. In particular, the native FLT diamond index differs by inversion from the positive geometric diamond in the descent argument. A checked conditional theorem keeps its hypotheses visible in the status page.

Build the changed main module with `lake build Paper60.<module>`. For the FLT companion follow `companions/ogg-port/README.md`. Report the actual declaration, unresolved hypotheses, replay command, and `#print axioms` output. The integrator runs the main and relevant companion audits before advertising new endpoints.
