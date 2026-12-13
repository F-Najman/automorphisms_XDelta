# Earlier Paper 60 forecast at `ba44ee5`, 13 December 2026

Historical snapshot. Use the [current handoff](../HANDOFF.md) for active targets and the [later forecast](2026-12-13-costs.md) for budgeting.

The planning estimate falls from **$2,560 to $2,200**, a decrease of $360 or 14.1%. Excluding deferred Ogg comparisons leaves **$1,800**. These figures estimate future paid-agent effort using the same planning scale as the previous table. Actual charges cannot be inferred from commits or axiom counts.

The comparison starts from the [rank-two branch](https://github.com/F-Najman/automorphisms_XDelta/commit/e8f2d64e00ad2d2fec55fc8cab4ba577273ae563) after the two-hour review. It ends at [ba44ee5](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/STATUS.md), including both Claude branches and the new Sections 7 and 8 work. The previous $2,560 total already excluded the standalone Abramovich theorem. Its removal gives no further dollar reduction here.

| Work package | Prior | Revised | Decrease | Evidence and open work |
|---|---:|---:|---:|---|
| Propositions 6.8 and 6.9, numerical scans | $0 | $0 | $0 | The finite numerical certificates are complete. Their application to CM spaces belongs to the CM package. |
| Independent proofs and explicit models | $325 | $235 | $90 | The compact analytic classifications now include X₁(18) and X₁(20). X₁(21), X₁(22), X₁(24), X₁(30), the ordinary X₀ cases and §5 isogeny paths remain. The octic model at level 21 concerns the larger subgroup {±1, ±8}. |
| Galois action, correspondences and modularity in §§3–5 | $450 | $450 | $0 | The new Picard applications still assume the relevant identity. Primitive irreducibility, conductor comparison and the geometric correspondence argument remain. |
| CM dimensions and Hecke certificates in §§6–8 | $700 | $560 | $140 | The cusp-space CM inequality holds for squarefree X₀ above 200. We have the trace or gonality inequality for every proper signed subgroup above 200. The main tasks are general character bounds, passage to the Jacobian, certificates for 107 residual X₀ levels and the §8 scan. |
| Large-level assembly | $40 | $15 | $25 | The numerical alternative is assembled. Connect the cases to the final geometric criterion after its hypotheses are proved. The cost of the missing hypotheses is included in the other packages. |
| Small-level automorphism bounds and descent | $550 | $460 | $90 | Four more Table 1 orders are settled at levels 75, 128, 144 and 192. Of 42 rows, 27 remain open, including seven with a finite list of candidate orders. Complete the bounds, specialization and descent. |
| Geometric classification, corollaries and audit | $95 | $80 | $15 | Corollary 1.2 is checked analytically at 13, 16, 18 and 20. Other deductions are conditional. Theorem 1.1 over the algebraic closure of ℚ and final integration remain. |
| Shared Ogg-related comparisons, deferred | $400 | $400 | $0 | Recheck coauthor exports before duplicating model, reduction and cusp-order comparisons. |
| **Total** | **$2,560** | **$2,200** | **$360** | |

## How to read the counts

- [Section 7](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/companions/gonality/SectionSeven.lean) covers the strict trace or gonality inequality for every signed subgroup above 438. The [107 residual X₀ levels](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/Paper60/SectionSeven/TraceTransfer.lean) lie between 201 and 438. The 107 successful levels from Remark 7.3 are a different group, above 500.
- [Section 8](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/companions/gonality/SectionEight.lean) gives at least 979 of 1,449 curves satisfying a strict numerical inequality. The paper's 1,362 count uses complete criteria. Subtracting these two counts would misstate the number of cases left.
- The [CM comparison](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/Paper60/SectionSeven/CM.lean) on the actual cusp space uses individual character bounds. Outside the 58 levels, the general argument still needs `RibetHeckeCount`. This comparison and the geometric steps account for most of the uncertainty.
- The 610 main and 128 gonality axiom reports passed on the pinned Lean environment with the existing unchanged numerical scan caches. GitHub has the separate branch `codex/paper60-large-levels`.

## Assignments proposed at that revision

1. Prioritize a proof of the required Hecke-character count, or sufficient individual character bounds for the CM comparison.
2. In parallel, use the [level-222 proof](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/notes/2026-12-13-level222.md) to target residual X₀ levels with reusable traces at divisors. Coordinate shared transfer lemmas.
3. Independently address the [remaining small-level orders](https://github.com/F-Najman/automorphisms_XDelta/blob/ba44ee510526c0e3f193dfbf5be2ce1248ef1d89/lean/notes/2026-12-12-section8-inventory.md), beginning with the seven rows already narrowed to finite sets.
4. Recheck the Ogg project when the independent work is complete.
