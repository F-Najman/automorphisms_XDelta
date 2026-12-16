# Section 8 CM bounds and the remaining 210 pairs

16 December 2026 · Paper 60 · branch `codex/paper60-intersection-conductor` · follows `18ea0a6a40ae`

[Explicit subgroups](../certificates/eightpairs/pairs.csv) · [Lean list](../companions/gonality/SectionEightPairs.lean) · [Reduction of Theorem 1.1](../companions/gonality/SectionEightExclusion.lean) · [Remaining numerical tests](../companions/gonality/SectionEightTraceJobs.lean)

## What is proved

Import [SectionSevenModularity](../companions/gonality/SectionSevenModularity.lean) in the joint FLT and gonality environment. For signed subgroups $-1\in\Delta$ of genus at least two with $13\le N\le 200$, the [coverage theorems](../companions/gonality/SectionEightCoverage.lean) in `Paper60.OggPort.Scan` give the following bounds.

| Result | Before | Now | Lean declaration |
|---|---:|---:|---|
| Point count and strict CM bound together | ≥672 | ≥976 of 978 | `small_point_cm` |
| Complete good-prime tests | ≥673 | ≥1,234 of 1,449 | `small_full_count` |
| Modularity in both models from the scan | ≥673 | ≥1,234 | `small_both_count` |
| Pairs left after removing the five exceptional ones | ≤771 | ≤210 | `remaining_count_le` |

The manuscript reports 1,362 complete tests. The difference of 128 is a gap in our **certified lower bound**. The scan proves modularity both for the compact complex analytic curve and for its arithmetic Fourier field over the algebraic closure of ℚ at every embedding into ℂ. The marked moduli model comparison remains separate.

`Paper60.OggPort.theorem11_iff_list ι` gives an **unconditional equivalence** between `AnalyticTheorem11` and modularity on the explicit 210 pairs for any one embedding $ι$. It uses the [proof above 200](2026-12-16-all-large-levels.md), the five positive cases, and the exhaustive signed subgroup enumeration. Each triple in `Scan.remainingPairs` consists of the level, the residue bit mask and the order of the subgroup. Bit $a$ means the residue $a$ belongs to the subgroup. `eligible_remaining` proves validity, size, sign, genus and nonexceptionality. `residual_listed` proves coverage. `remainingPairs_spec` proves distinctness, length and support on the 68 entries of `leftLevels`. These are **possible** residual pairs. Some already have independent proofs on the model or table branches.

## How the lower bound changes

| Step | New pairs counted | Cumulative |
|---|---:|---:|
| Original point and CM tests | 672 | 672 |
| 28 further levels with a uniform CM bound | 234 | 906 |
| 19 levels with a character calculation for each subgroup | 70 | 976 |
| Extra trace case at 105 | 1 | 977 |
| 87 levels with a common inert prime, replacing 493 by 656 | 163 | 1,140 |
| 30 further levels with uniform CM and trace, replacing 270 by 340 | 70 | 1,210 |
| 69, 75, 120 and 192, replacing 23 by 47 | 24 | 1,234 |

[PointCM](../companions/gonality/SectionEightPointCM.lean) and [Coverage](../companions/gonality/SectionEightCoverage.lean) select one lower bound per level. The three groups of trace levels are pairwise disjoint. The point-count computation falls two short of 978, one at 75 and one at 144. The paper treats the former separately and uses the norm difference at 5 for the latter.

* [Trivial character](../companions/ogg-port/CheckEightTrivial.lean) and [uniform bounds](../companions/ogg-port/CheckEightUniform.lean) exploit the unit correction at discriminants −3 and −4. The trace work also uses the trivial-character bounds at 16 levels with no passing point-count row.
* [Kernel multiplicities](../companions/ogg-port/CheckEightFibers.lean) follow by descending induction from the verified cumulative character counts. [Conductors](../companions/ogg-port/CheckEightConductor.lean) are recovered from the kernel. [Character bounds](../companions/ogg-port/CheckEightScore.lean) use the conductors of the character and its square and the genus of its kernel. [The subgroup checker](../companions/ogg-port/CheckEightMasks.lean) combines them with the enumerated subgroups. [The level-48 argument](../companions/ogg-port/CheckEightSharper192.lean) limits the conductor-12 type to 4 at 96 and 9 at 192, counting old copies.
* [Inert witnesses](../companions/ogg-port/CheckEightInert.lean) make the CM norm vanish. [Further trace witnesses](../companions/ogg-port/CheckEightTransfer.lean) use the dimension inequality. [Four mixed levels](../companions/ogg-port/CheckEightMixed.lean) use traces at 2, 2, 7 and 5 respectively. At 120 the trace lower bound is 80 against 64.

## Next proofs

The [CSV](../certificates/eightpairs/pairs.csv) joins all 210 masks to the manuscript logs by reconstructing the generated subgroups. It gives the generators, index, genus, recorded tests, status of the strict CM inequality and proposed assignment. The logs supply suggested primes and labels only. The [Lean partition](../companions/gonality/SectionEightTraceJobs.lean) checks distinctness, membership, completeness, primality, coprimality and the CM hypotheses independently. The [CM calculation](../companions/gonality/SectionEightCM.lean) proves $2\dim S_2^{\mathrm{CM}}+1<g$ on 178 of the 210 rows, including **all 127** ordinary trace jobs. Failure to certify this inequality on another row makes no claim about its actual CM dimension.

1. Prove `Scan.TraceInputs` for the individual subgroups. `Scan.trace_cm` supplies the CM hypothesis. `Scan.both_of_trace_job` needs only $\operatorname{Re}\operatorname{tr}(\langle p\rangle^{-1}T_p^2)>(p+1)^2$ for the specified subgroup. Start with the 40 jobs at 2. There are also 33 at 3, 38 at 5, 15 at 7 and one at 11. An estimate uniform over all subgroups is stronger than needed.
2. Independently prove `Scan.DifferenceInput` at $N=144$, $\Delta=\langle121,71\rangle$, index 4, genus 57. Use $p=5$ and show `fullTrace - 2 * cmTraceBound > 36`. [The comparison](../companions/ogg-port/CheckScanCriterion.lean) converts this to Proposition 4.1(b). The CM upper bound 28 alone gives equality at the dimension cutoff.
3. Match `Scan.otherPairs` to the [separate ordinary, X₁ and Table 1 proofs](2026-12-16-x0-42-56-integration.md). There are 82 rows after removal of the five positive cases from the manuscript’s 87. Check Opus’s branch before taking any model or order task. Neither the count of 210 nor the count of 82 deducts the already proved individual orders.

`Paper60.OggPort.theorem11_iff_other_of_scans` reduces Theorem 1.1 to those 82 rows **assuming both numerical inputs**. The 127 trace inequalities and the level-144 norm difference remain to be proved. The numerical tasks can proceed independently of Opus.

## Verification

The source is the working `main.tex` at `395e542` with local edits, SHA-256 `ab3b30abeae6018f3f2367b1711060b1351777fdff198898d987ce4eaca85b00`. Lean 4.37.0-rc1, Mathlib `31ce06eaadf4`, TauCeti `0f7badd622bd`, FLT `6e837e753555`. This round used incremental builds with the pinned dependencies. The ordinary and joint audits overlap. The new modules and the updated joint entry point also passed kernel replay. The axiom reports used only the standard axioms.

From `lean/`, with [the pinned dependencies](../README.md#flt-companion) and a built gonality checkout, run

```bash
ulimit -s 262144
python3 -B certificates/eightpairs/report.py --check
bash companions/ogg-port/replay.sh ../../flt-paper60
bash companions/ogg-port/replay-joint.sh ../../flt-paper60 ../../formalization_papers/gonality-density
```

For optional regeneration with SymPy and SageMath, run

```bash
python3 -B certificates/eightinert/generate.py --check --jobs 4
python3 -B certificates/eighttransfer/generate.py
python3 -B certificates/eight192/generate.py
python3 -B certificates/eightpairs/report.py
```

The [level-120 eta certificate](../companions/ogg-port/CheckEightTrace120Eta.lean) records the inputs to the existing residual generator inline. The [level-121 calculation](../companions/ogg-port/CheckEightInert121.lean) and [Brandt checker](../companions/ogg-port/CheckEightInertBase.lean) are handwritten. The proof does not read the CSV, the logs, Sage outputs or Python code at runtime.
