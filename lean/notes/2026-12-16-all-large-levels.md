# Every signed subgroup at every level above 200

16 December 2026 · Paper 60 · branch `codex/paper60-intersection-conductor` · follows `ef6ab78`

## Result

Import [SectionSevenModularity](../companions/gonality/SectionSevenModularity.lean) in the joint FLT and gonality environment. For every $N>200$ and every $\Delta\le (\mathbf Z/N\mathbf Z)^\times$ containing $-1$, [`Paper60.OggPort.modular_above200_all`](../companions/gonality/SectionSevenAll.lean) proves that all automorphisms are modular. This holds both for the compact complex analytic curve and for its arithmetic Fourier function field over $\overline{\mathbf Q}$, for every embedding into $\mathbf C$.

[The two order theorems](../companions/gonality/SectionSevenReduction.lean), `analytic_order_above200` and `fourier_order_above200`, identify the full order with the normalizer formula
$$i_\Delta\frac{\psi(N)}{\psi(N^*)}w^*,\qquad i_\Delta=[(\mathbf Z/N\mathbf Z)^\times:\Delta].$$

There are no exceptions left above 200. The identification with a separately marked moduli model and the geometric Jacobian comparison remain independent tasks. The proof uses the working manuscript at `395e542` with local edits to `main.tex` (SHA-256 `ab3b30abeae6018f3f2367b1711060b1351777fdff198898d987ce4eaca85b00`). It does not depend on the parallel small-model work after `1709afb`.

## Priority levels

Write $i=i_\Delta$ and let $d$ be the dimension of the CM cusp space including oldforms. [CheckDeltaMargin](../companions/ogg-port/CheckDeltaMargin.lean) gives these bounds for every signed subgroup, including the full group.

| Level | Proper signed subgroups | Lower bound for genus | Upper bound for $d$ | Lean theorem in `Paper60.OggPort.Scan` |
|---:|---:|---:|---:|---|
| 1080 | 80 | $192i+1$ | $96i-32$ | `bounds_1080` |
| 1440 | 161 | $256i+1$ | $128i-64$ | `bounds_1440` |

The genus bound comes from the cover of $X_0(N)$. The individual character contributions are bounded by 96 and 128 respectively. The trivial character contributes at most 64 in either case. Since it occurs in every annihilator, it supplies the strict saving even when other characters attain the upper bound. [CheckDeltaWeak](../companions/ogg-port/CheckDeltaWeak.lean) also proves the original sufficient inequalities `perDelta_1080` and `perDelta_1440`.

## The remaining 29 levels

[SectionSevenAll](../companions/gonality/SectionSevenAll.lean) checks that the 58 exceptions to the uniform CM estimate partition into groups of 17, 13 and 28. Here are the 29 new levels after the two priority cases. The earlier argument already supplied 27 common inert-prime cases.

| Method | Levels | Proper signed subgroups |
|---|---|---:|
| Original score, nonpositive weights | 480, 640, 784, 800 | 189 |
| Original score, at most one positive contribution | 207, 213, 240, 279, 285, 351, 392, 429, 504, 720, 756 | 443 |
| Sharper bound from units | 216, 225, 252, 300, 320, 324, 336, 360, 375, 400, 600, 648, 675 | 336 |
| Common inert prime 23 | 384 | 16 |

* [CheckDeltaWeight](../companions/ogg-port/CheckDeltaWeight.lean) sums $24B(\chi)-12(g_0-1)$ over the characters trivial on $\Delta$. A negative sum suffices. [The uniqueness argument](../companions/ogg-port/CheckDeltaSingleLevels.lean) bounds the number of characters with positive weight.
* [`Scan.twice_by`](../companions/ogg-port/CheckDeltaUnits.lean) gives twice the usual left side of the upper bound for discriminants $-3$ and $-4$, for arbitrary nebentypus. The two complex embeddings count the same number of forms. A unit distinguishes their compatibility conditions on the finite characters, so these two sets are disjoint. [The adjusted bounds](../companions/ogg-port/CheckDeltaAdjustedLevels.lean) also use the trivial-character estimate at 216. [Level 225](../companions/ogg-port/CheckDeltaPair.lean) allows two characters with the same positive type.
* At 384 the [oldforms at 23](../companions/ogg-port/CheckDeltaSeventy.lean) give $608>576$. The prime is inert in every possible CM field, so the CM term vanishes. The same method gives an independent proof at 648, with $664>576$. There are [alternate witnesses at 11](../companions/ogg-port/CheckDeltaOdd.lean) for 225, 300 and 675. These four overlaps are counted only once.

`Scan.proposition71` proves that one of the good-prime conditions holds throughout $N>200$. `Scan.both_of_full` applies the actual modularity criterion. This proves the needed conclusion for the ranges of Proposition 7.1(a–c) by an alternative computation. It bypasses the manuscript’s count of 63 failures of an earlier sufficient inequality and the specific modular-symbol scan. It makes no claim to reproduce those intermediate outputs.

## Small levels

[`theorem11_iff_residual`](../companions/gonality/SectionSevenReduction.lean) reduces `AnalyticTheorem11` to exclusion for signed subgroups with $13\le N\le 200$, genus at least two, outside the five known exceptional pairs, and failing the full test. It suffices to prove this on the arithmetic Fourier fields at one embedding.

[`Scan.residual_count_le`](../companions/gonality/SectionEightResidual.lean) proves the upper bound $1449-673-5=771$. The 673 complete tests are disjoint from the five exceptional pairs by modularity. The bound does not subtract the separately classified curves, which may overlap the complete tests. A useful next step is to apply the new unit correction and character sums where the [numerical alternatives](../companions/gonality/SectionEight.lean) already hold. Prove disjointness before combining counts.

## Verification

Lean 4.37.0-rc1, Mathlib `31ce06eaadf4`, TauCeti `0f7badd622bd`, FLT `6e837e753555`. With [the pinned dependencies](../README.md#flt-companion) and SymPy, from `lean/` run

```bash
ulimit -s 262144
python3 -B certificates/deltaodd/generate.py
python3 -B certificates/deltaseventy/generate.py
bash companions/ogg-port/replay.sh ../../flt-paper60
bash companions/ogg-port/replay-joint.sh ../../flt-paper60 ../../formalization_papers/gonality-density
```

The two generators reproduced the three new eigenform files byte for byte. The incremental audit used cached pinned dependencies. It checked 1,546 reports across 404 ordinary FLT companion modules and 1,331 across 367 joint modules, including 41 at the application root. The audits overlap. The 17 new FLT modules, three new joint modules and updated joint root passed separate kernel replay. Only `propext`, `Classical.choice` and `Quot.sound` appeared. The main project imports are unchanged.

### Optional subgroup counts

[The enumerator](../certificates/deltasubgroups/check.py) starts at $\{\pm1\}$ and joins one unit at a time. It agrees with the existing subgroup totals in the 28 available per-level logs. The fast report includes the distribution by index. The optional [Lean replay](../certificates/deltasubgroups/replay.sh) checks each count using [the existing exhaustive checker](../Paper60/IndependentWork/GenusEnumeration/Result.lean) and [the proper-subgroup count](../certificates/deltasubgroups/Count.lean). It checks the masks, sizes, distinctness, base subgroup and closure under adjoining every unit, then removes the full group.

```bash
python3 -B certificates/deltasubgroups/check.py
lake build Paper60.IndependentWork.GenusEnumeration.Result
lake env bash certificates/deltasubgroups/replay.sh
```

The Lean certificates give 80 proper subgroups at 1080, 161 at 1440 and 984 at the other 29 levels. The aggregate `Paper60.LargeSubgroups.total` is 1,225. In the joint environment, the following also checks that the two lists of levels agree.

```lean
import Total
import SectionSevenModularity
open Paper60.OggPort Paper60.LargeSubgroups

example : (remainingIntermediate.map countAt).sum = 1225 := by
  rw [show remainingIntermediate = levels by decide +kernel, total]
```

The optional proofs take several minutes. Set `PAPER60_COUNT_JOBS` for parallel checks if memory permits. The modularity proof itself does not import these counts.
