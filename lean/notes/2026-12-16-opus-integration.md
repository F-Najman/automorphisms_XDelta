# Paper 60 integration and remaining effort, 16 December 2026

This checkpoint joins the 54 Opus commits from `4af5973` through `517da48` to the [general Galois and geometric arguments](2026-12-16-general-galois.md) at `d59c4a8`. The working manuscript is at `395e542` with local edits to the Hurwitz remark. The table indices below are zero-based. The arithmetic results concern the Fourier fields over the algebraic closure of ℚ.

## What changed

* [X₀(128)](../Paper60/OpusFour/X128Full.lean) has genus 9 and exactly **128 automorphisms**, all modular. The centralizer argument rules out 384. This is the ordinary base curve. Table 1 row 39 is a different curve at the same level.
* In Table 2 the entries at indices 5 and 15 have full orders **336 at level 98** and **648 at level 162**. All their automorphisms are modular. [The arithmetic proof](../companions/ogg-port/CheckOpusFourOrders.lean) treats the ten exact Table 2 orders together and transfers the level-128 result.
* [The two order lists](../companions/ogg-port/CheckOpusFourBounds.lean) bound the full geometric group on every row. `table1_geometric_bounds` and `table2_geometric_bounds` prove membership for each Fourier field. The checked singleton counts are **26/42** and **10/28**. Rows 14 and 30 retain their exceptional orders 12 and 96. Rows 6 and 27 retain the [sharper Hurwitz exclusions](../Paper60/NearHurwitzWork/RefineHurwitz.lean). The tables overlap, so their counts should be reported separately.
* The [Hurwitz remark](../Paper60/OpusFour/HurwitzRemark.lean) collects ten previously settled rows. Its proof uses bounds on centralizers. The two exact centralizer orders in the manuscript remain open.
* The [analytic package](../Paper60/OpusFour/README.md) includes cover degrees, ramification, deck groups, possible orders and reductions of sextics. The finite-field calculations alone do not identify the sextics with the modular curves in characteristic zero.

## Five unconditional descents

The [Hecke comparison](../companions/ogg-port/CheckOpusFourHecke.lean) transfers the two cusp-space polynomials for each row to the 2-adic Tate module. Frobenius separates the two eigenspaces. Every automorphism commutes with the deck involution and descends along the double cover. The [arithmetic descent](../companions/ogg-port/CheckOpusFourDescent.lean) gives a unique restriction on the base Fourier field, characterized by commutation with the actual inclusion of Laurent series.

| Table 1 index | Base level | Prime | Genus upstairs | Order if the base has only modular automorphisms |
|---:|---:|---:|---:|---:|
| 15 | 40 | 13 | 7 | 8 |
| 18 | 42 | 5 | 9 | 16 |
| 28 | 56 | 19 | 9 | 32 |
| 29 | 60 | 13 | 15 | 16 |
| 38 | 120 | 13 | 33 | 64 |

For each row, use `Paper60.table1_row15_central`, `Paper60.table1_row15_descends`, `Paper60.OpusFour.row15_fourier_descends` and `Paper60.table1_row15_genus_full_aut_of_base` with the corresponding row number. Only the last result assumes modularity on the base. None of these five conditional orders contributes to the singleton count.

For rows 4, 7, 19 and 32 the [remaining reductions](../companions/ogg-port/CheckOpusFourRemaining.lean) supply the Tate comparison under the explicit `CuspTests` for levels 26, 28, 44 and 69. The tests on weight-two cusp forms and modularity on the corresponding bases still need proofs. The other seven unresolved indices are 3, 5, 6, 9, 12, 27 and 37. The [level-96 comparison](../companions/ogg-port/CheckRow96.lean) already handles the Frobenius step for row 37.

## Planning estimate

These are rough estimates of remaining effort in historical API dollars. The [last integrated table](2026-12-15-table1-integration.md#planning-estimate) preceded the ordinary X₀ batch. The forecast in the middle column was made during the Opus run, before the general §§3–5 proofs were checked. No API billing data entered this revision. A separate proof of Abramovich's theorem is outside the chosen route.

| Remaining work | Last integrated table | Mid-run forecast | Integrated now |
|---|---:|---:|---:|
| Numerical scans in Propositions 6.8 and 6.9 | $0 | $0 | $0 |
| Independent models and proofs | $80 | $50–60 | $50–60 |
| Galois action, Hecke and modularity in §§3–5 | $310–340 | $310–340 | $190–230 |
| CM dimensions and Hecke certificates in §§6–8 | $95 | $95 | $85–95 |
| Large-level assembly | $10 | $10 | $10 |
| Small-level bounds, specialization and descent | $200–230 | $135–165 | $125–155 |
| Geometric theorem, corollaries and audit | $45–55 | $45–55 | $45–55 |
| **Subtotal before Ogg** | **$740–810** | **$645–725** | **$505–605** |
| Deferred Ogg comparisons | $175–235 | $175–235 | $175–235 |
| **Total** | **$915–1,045** | **$820–960** | **$680–840** |

The midpoint is **$760**, down $130 from the mid-run forecast and $220 from the last integrated table. The largest change, $115 at the midpoint, comes from the [general proofs](2026-12-16-general-galois.md#trace-normalization-and-remaining-inputs) on primitive coordinates, Frobenius squares, gonality and the two trace reductions. The CM comparison gets a small allowance reduction for the new self-twist comparison. There is still a gap between the packet count and §6. The small-level allowance reflects the five descents and two additional exact Table 2 orders. The largest uncertainties are the intersection formula, compatible adjoints, primitive irreducibility for other characters, and the remaining base-curve exclusions.

For the next small-level proof, [bound the order at level 96](2026-12-15-table1-integration.md#what-remains-at-level-96) or prove modularity of the base X₀(40). Either would give another exact Table 1 order immediately. The general correspondence and primitive-form tasks can run independently.

## Verification

The [Opus replay instructions](../Paper60/OpusFour/README.md#replay) regenerate 64 Lean files. They matched byte for byte in a scratch directory. The level-60 generator and its output now also agree in the cusp description. The ramified gcd values are 2, 6, 10 and 30. The Lean definition already had these values.

With the [pinned dependencies](../README.md#build-and-audit) and prepared [FLT companion](../companions/ogg-port/README.md#replay), run from `lean/`.

```bash
ulimit -s 262144
lake build Paper60.OpusFour.All
lake env leanchecker -v Paper60.OpusFour
lake build Paper60
lake env lean -j3 -s65536 Audit.lean
bash companions/ogg-port/replay.sh PATH_TO_FLT
```

This integration used the focused Lake build and checked the complete `Paper60.lean` import and `Audit.lean` against cached dependencies. The main audit covered **2,076 reports**, including 238 additional endpoints. The companion audit covered **964 reports in 231 modules** with unchanged dependencies reused. The five new companion modules were recompiled. Only `propext`, `Classical.choice` and `Quot.sound` appeared. The companion is built separately because the two full umbrellas have a known import conflict.

Kernel replay from imports passed for all **98** Opus modules and the **five** new companion modules. For memory control the integration ran the toolchain's `LeanChecker.replayFromImports` in small batches. The 14 modules whose initial direct compilation differed from the Lake objects, the eight level-60 modules and the corrected `Ramified60` dependency also passed a final replay using the Lake objects.
