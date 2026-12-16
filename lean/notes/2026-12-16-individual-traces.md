# Individual Hecke traces in Section 8

16 December 2026 · Paper 60 · branch `codex/paper60-intersection-conductor` · follows `afb5590ad8eb`

[Trace jobs and dependencies](../certificates/eighttrace/trace-jobs.csv) · [Lean witnesses](../companions/gonality/SectionEightTraceResults.lean) · [Reduction to 61 tests](../companions/gonality/SectionEightTraceFinal.lean) · [Previous 210-pair list](2026-12-16-section-eight-cm.md)

The [subsequent signed eta calculation](2026-12-16-signed-eta.md) proves four more individual jobs. The linked CSV includes those results. The counts below record the earlier uniform step.

## Result

Import [SectionSevenModularity](../companions/gonality/SectionSevenModularity.lean) in the joint FLT and gonality environment. For $13\le N\le200$, at least **1,274 of 1,449** signed subgroups of genus at least two pass a complete good-prime test. `Paper60.OggPort.Scan.family_full_count` gives the lower bound. `family_both_count` gives modularity on the compact complex analytic curves and their arithmetic Fourier fields over the algebraic closure of ℚ for every embedding into ℂ.

`Paper60.OggPort.theorem11_iff_pending` reduces the project’s analytic Theorem 1.1 to the explicit list `Scan.pendingPairs` on one embedding. It contains **170 pairs on 54 levels**, after removing 40 out of the [previous 210 candidates](../companions/gonality/SectionEightPairs.lean). These 170 include 87 individual trace jobs, one norm difference at level 144 and 82 cases for separate arguments. The five positive cases have already been removed. The list still includes previously proved orders until those proofs are connected to the classification.

## The 14 levels

For these levels, a lower bound from a Hecke-stable space on $X_0(N)$ works simultaneously on every intermediate curve. Each certificate checks the theta differences, cusp conditions, linear independence, Hecke matrix and its trace, with the CM hypothesis supplied by the [previous dimension proofs](2026-12-16-section-eight-cm.md). The displayed numbers are contributions to $\operatorname{tr}(T_p^2)$, so lower bounds suffice.

| Prime | Levels and lower bounds | Cutoff | New pairs |
|---:|---|---:|---:|
| 2 | [93](../companions/ogg-port/CheckTraceFamily93.lean) gives 15, [117](../companions/ogg-port/CheckTraceFamily117.lean) gives 27, [125](../companions/ogg-port/CheckTraceFamily125.lean) gives 22 | 9 | 6 |
| 3 | 88 gives 24, 112 gives 32, 160 gives 48, 200 gives 52 | 16 | 10 |
| 5 | 78 gives 64, 102 gives 80, 114 gives 100 | 36 | 10 |
| 7 | 66 gives 72, 68 gives 88, 150 gives 92 | 64 | 9 |
| 11 | 90 gives 168 | 144 | 5 |

Of the 40 new conclusions, 32 use the prime from the original computation. At 66 and 68 two rows each use 7 instead of 5 and 3 respectively. At 90 four rows use 11 instead of 7. These eight alternative witnesses prove modularity without asserting the original inequalities. The [finite accounting](../companions/gonality/SectionEightTracePlan.lean) checks these counts.

## What to prove next

Filter the [trace table](../certificates/eighttrace/trace-jobs.csv) to `status = prove`. The unique key is the pair of level and subgroup mask. The source columns identify the proof each dependent row uses. Compare the [original table](../certificates/eightpairs/pairs.csv) for genera and the manuscript outputs. Only the Lean data enter the proofs.

| Prime | Original jobs | Solved by the 14 levels | Still listed | Sufficient individual proofs |
|---:|---:|---:|---:|---:|
| 2 | 40 | 6 | 34 | 29 |
| 3 | 33 | 12 | 21 | 16 |
| 5 | 38 | 12 | 26 | 14 |
| 7 | 15 | 9 | 6 | 2 |
| 11 | 1 | 1 | 0 | 0 |
| **Total** | **127** | **40** | **87** | **61** |

* [Subgroup inclusion](../companions/gonality/SectionEightTraceMax.lean) saves 22 proofs. The trace is a sum of nonnegative contributions over characters trivial on the subgroup. For $H\le K$, a lower bound at $K$ works at $H$.
* [Level transfer](../companions/gonality/SectionEightTraceDivisor.lean) saves four further proofs. Each primitive form and degeneracy divisor compatible with the lower subgroup is still an index upstairs when the higher subgroup reduces into it. This applies from 40 to 80, from 42 to 84 and twice from 72 to 144.
* `Paper60.OggPort.pendingTraces_iff_basic` proves that the 61 inequalities in `Scan.BasicTraces` are equivalent to the full 87 remaining trace inputs. The 26 transferred cases depend on their sources. They are **not** counted in 1,274. For each of the 61 jobs it suffices to prove `Scan.TraceTest` on the single indicated subgroup. The CM bound is available through `Scan.trace_cm`.
* Start with the 29 jobs at 2. At levels where the ordinary curve fails the test, seek a contribution from nontrivial characters. For a separate assignment take `Scan.DifferenceInput` at 144 and 5. This is a different subgroup from the level-144 trace jobs. Keep model and order work with Opus.

`Paper60.OggPort.theorem11_iff_other_of_basic` leaves the other 82 cases **conditional on the 61 inequalities and the level-144 norm difference**. Identification with the marked moduli model remains a separate comparison.

## Verification

The source and dependency revisions are the same as in the [CM computation](2026-12-16-section-eight-cm.md#verification). The [generator](../certificates/eighttrace/generate.py) reuses the Section 7 lattice search and the earlier Section 8 checker. At 125 it uses a lattice of index 25 in the maximal order. At 200 it starts with the diagonal Gram matrix with entries 2, 2, 100, 100. Regeneration is optional. From `lean/`, with SageMath and SymPy available, run

```bash
python3 -B certificates/eighttrace/generate.py --check --jobs 3
python3 -B certificates/eightpairs/report.py --check
python3 -B certificates/eighttrace/report.py --check
```

For Lean, use the [ordinary and joint replay commands](2026-12-16-section-eight-cm.md#verification). The larger shell enumerations, especially at 90 and 150, can take many minutes. The joint entry point prints the axioms of the resulting theorems.
