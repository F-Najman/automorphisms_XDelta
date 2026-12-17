# Section 8 at 2, 17 December 2026

[The joint entry point](../companions/gonality/SectionSevenModularity.lean) imports
[the reduction](../companions/gonality/SectionEightEisenResults.lean). All names
below are in `Paper60.OggPort`.

## What remains

* `Scan.both_count_after_traces` gives a lower bound of **1,295** from the scan.
  This is 17 more than the previous 1,278. The paper's numerical target is 1,362.
* `Scan.both_count_after_eisen` gives **at least 1,354 of 1,449** after the
  [59 separate order proofs](2026-12-17-order-integration.md). Both counts concern
  modularity on the analytic curve and the arithmetic Fourier field. Each proof
  bounds the complement by a list of subgroups, so overlapping successes cannot
  inflate the count.
* The five positive cases are separate. `theorem11_iff_after_eisen` reduces
  `AnalyticTheorem11` to `ExclusionOn Scan.afterEisen ι` for any embedding ι.
  The [90 remaining pairs on 36 levels](../certificates/eightpairs/open-jobs.csv)
  include 66 trace rows, one norm difference at 144 and 23 order questions.
* `Scan.open_iff_residual` reduces the old `Scan.OpenTraces` to
  `Scan.ResidualTraces`. There are **41 independent tests** at the four primes
  (12 at 2, 13 at 3, 14 at 5 and 2 at 7). The other 25 follow by subgroup
  inclusion (21) or change of level (4). Given those 41 tests and
  `Scan.DifferenceInput`, `theorem11_iff_residual_orders` leaves precisely
  the 12 ordinary and 11 Table 1 orders.

## New witnesses

Each entry is a **lower bound** on the full trace of $T_2^*T_2$, sufficient
when strictly greater than 9. The subgroup masks occur in
[`Scan.eisenJobs`](../companions/gonality/SectionEightEisenReduction.lean).
The list includes 16 direct tests and one application of inclusion.

| Level | Subgroup orders | Lower bounds in the same order |
|---|---|---|
| 17 | 2 | 13 |
| 19 | 2 | 18 |
| 23 | 2 | 31 |
| 25 | 2 | 28 |
| 27 | 2 | 30 |
| 29 | 4, 14 | 16, 16 |
| 31 | 10 | 15 |
| 37 | 4, 6, 18 | 32, 12, 12 |
| 43 | 6, 14 | 26, 20 |
| 61 | 12, 20, 30 | 33, 23, 23 |
| 81 | 18 | 18 (exact) |

[The series construction](../companions/gonality/SectionEightEisenstein.lean)
sums TauCeti weight-one Eisenstein series over a row indexed by $i$ and
normalizes by $-\\pi\\mathrm{i}/N$. Its constant is $N-2i$ for a nonzero
residue in the standard range and zero for the zero residue. The coefficient at
$n>0$ is $2N$ times the difference between the numbers of divisors congruent to
$i$ and $-i$ modulo $N$.

[The cusp criterion](../companions/gonality/SectionEightEisenUnit.lean)
allows unit row indices at composite level. For a cusp represented by a
matrix with first column $(a,c)$ it treats a unit $c$ using a cyclic convolution.
For nonunit $c$, the normalized constant is the average of
$\\beta(ia+yc)$ over $y$ modulo $N$. The
[period identities](../companions/gonality/SectionEightEisenPeriods.lean)
check the simplification of this average at 25 and 27. The same file proves
`Eisen.UnitRow.periods_pending` for 81 and the six other composite levels at 2. For prime levels,
[the shorter criterion](../companions/gonality/SectionEightEisenBoundary.lean)
uses just the two types of cusp.

[Descent](../companions/gonality/SectionEightEisenForms.lean) uses signed
orbits under the specified subgroup. In [the trace theorem](../companions/gonality/SectionEightEisenTrace.lean)
the columns of $A$ represent $T_2$ and those of $D$ represent the **inverse**
diamond at 2. The direct diamond occurs in the coefficient formula for $T_2$.
Lean checks independence using a minor, proves both operator formulas by
Sturm and uses Petersson positivity to bound the full trace below by
$\\operatorname{tr}(DA^2)$. No claim that these forms span the full space is needed.

At level 37 with subgroup order 18 the products give only 8.
[The combined proof](../companions/gonality/SectionEightEisenTheta37.lean)
adjoins the existing [theta combination](../Paper60/Exceptional37Work/Relation37.lean)
$2f_{37a}$. A four-coefficient minor proves independence and the enlarged
space gives 12. The order-six subgroup inherits this bound by inclusion.

## Exact trace at level 81

[The level-81 proof](../companions/gonality/SectionEightEisen81.lean)
gives `Scan.Eisen.Level81H18.trace81_eq` with no hypotheses. The subgroup
has order 18, generator 8 and mask `0x1028140a05028140a0502`. Its trace
of $T_2^*T_2$ is **18**, strictly greater than 9.

[The dimension argument](../companions/gonality/SectionEightEisenExact.lean)
compares the two copies of the cusp space with the Tate module. The genus
formula gives dimension 10. The ten [invariant combinations](../companions/gonality/SectionEightEisen81Orbit.lean)
are cuspidal by [the boundary check](../companions/gonality/SectionEightEisen81Boundary.lean).
Their coefficient minor is 78732 times the identity, so they form a basis.
Lean checks the coefficients through degree 108 in three blocks, then checks
[the two operators](../companions/gonality/SectionEightEisen81Operators.lean)
through the Sturm bound 54. The general theorems `Scan.Eisen.dimension`
and `Scan.Eisen.matrix_trace_exact` are available for other levels.

## Next calculations

Filter the CSV to `job = trace` and `prime = 2`. The open levels are
33, 35, 39, 45, 57 and 63. Use the full mask to distinguish the four
order-12 subgroups at 63. The order-four subgroup at 25 is a separate
Table 1 task. At composite levels the current cusp criterion needs unit indices.

## Verification

Use the [joint replay instructions](2026-12-16-section-eight-cm.md#verification)
with Lean 4.37.0-rc1, Mathlib `31ce06eaadf4`, TauCeti `0f7badd622bd`
and FLT `6e837e753555`. The joint script builds the additional TauCeti
weight-one and cusp imports. Budget substantial RAM for the larger modules.
The joint verifier compiles the modules sequentially.

From `lean/`, the consistency checks are

```bash
python3 -B certificates/eightpairs/report.py --check
python3 -B certificates/eighttrace/report.py --check
python3 -B certificates/eightpairs/orders.py --check
python3 -B certificates/eighttrace/prime.py --check
```

The last command needs SageMath's Python. It regenerates all 16 data modules
in memory. Lean independently verifies the data with `decide +kernel`.
With the joint objects on `LEAN_PATH`, run
`python3 -B certificates/eightpairs/orders.py --lean | lean -s65536 --stdin`
to compare the two lists of triples with `Scan.remainingOrders` and
`Scan.afterEisen`.

The initial run rebuilt the first 15 numerical modules and their supporting proofs
in the existing joint environment. The largest numerical check used about
52 GiB of resident memory. Allow headroom above this for a serial replay.
The main audit checked 2,318 axiom reports, the 30 affected companion modules
checked 118 and the joint entry point checked 122. The reports overlap.
The new endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
A separate kernel replay checked the supporting arguments, the reduction
and the joint entry point. The numerical data were checked during compilation.
The four consistency scripts and the Lean comparison of both lists passed.

The level-81 update passed all 126 reports at the joint entry point. Its
exact trace depends only on `propext`, `Classical.choice` and `Quot.sound`.
The dimension, matrix data, trace assembly, subgroup counts and joint entry
point also passed a separate kernel replay. The full coefficient, operator
and boundary checks ran during compilation with `decide +kernel`. All four
consistency scripts and the new ordered-list comparison passed.
