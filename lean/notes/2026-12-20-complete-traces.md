# Completing the Section 8 traces

[SectionEightCompleteTraces](../certificates/eighttrace/inert/SectionEightCompleteTraces.lean)
proves `Paper60.OggPort.Scan.all_residual_traces : ResidualTraces` for all
41 residual jobs. It also proves `difference_pair_modular` for the separate
order-12 subgroup at level 144. The latter gives both analytic modularity
and Fourier modularity for every embedding. The two results have separate
roles in the classification.

## The last eight ordinary tests

After [the tests at 7](2026-12-20-seven.md), the threshold at 5 is 36.
We use subspaces stable under the Hecke and diamond operators. The trace
of ⟨5⟩⁻¹T₅² on any such subspace gives a lower bound for the full trace.
The names below refer to `Paper60.OggPort.Scan.Five`.

| Level and group | Dimension used | Certified lower bound |
|---|---:|---:|
| 84A | 8 | 56 |
| 84B | 7 | 52 |
| 84C | 7 | 40 |
| 96A | 8 | 40 |
| 96B | 10 | 40 |
| 108A | 5 | 45 |
| 108B | 6 | 44 |
| 72C, lifted to 144 (order 24) | 7 | 36 at 72, strictly more at 144 |

For 96A the CM estimate uses `cm_96_of_type` from `CheckEightSharper192`.
For 96B we verify invariance using the two generators 7 and 17 modulo sign.
For [the order-24 subgroup](../companions/gonality/SectionEightFive144Result.lean)
at 144, send each degeneracy index t at 72 to 2t at 144. This misses the
index 1 of a form with positive contribution, which exists because the
trace at 72 is positive. Hence the inequality is strict.

## The order-12 subgroup at 144

Use the prime 23 for the subgroup with mask
`0x800002800002800002800002800002800002`. The proof uses the norm
criterion directly. The specific auxiliary estimate `DifferenceInput` at 5
is unnecessary and remains unproved here.

1. At level 72 an eight-dimensional subspace has trace 304 for
   ⟨23⟩⁻¹T₂₃². At level 36 a basis of three forms gives full trace zero.
2. An even degeneracy index at level 72 would give a compatible summand
   at level 36 with the same norm. It must vanish. On the nonzero support
   at 72, the maps t ↦ t and t ↦ 2t have disjoint images at 144. Thus
   [Inert.twice72](../companions/gonality/SectionEightInertTransfer.lean)
   bounds the trace at 144 below by twice the trace at 72.
3. The possible CM discriminants are −3, −4, −8 and −24. All are inert at
   23, so the CM contribution is zero. In
   [Inert.difference_bound](../companions/gonality/SectionEightInertNorm.lean)
   Lean proves the non-CM norm minus the CM norm is at least 608.
   This exceeds (23 + 1)² = 576.

## Classification

[SectionEightTracesToOrders](../companions/gonality/SectionEightTracesToOrders.lean)
uses the original lists and accepts the modularity conclusion for the
order-12 subgroup. Import
[SectionEightOrdersAfterTraces](../certificates/eighttrace/inert/SectionEightOrdersAfterTraces.lean)
in the joint environment. In `Paper60.OggPort` the two endpoints are

```lean
theorem11_iff_orders_after_traces (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
  AnalyticTheorem11 ↔ ExclusionOn Scan.remainingOrders ι

analyticTheorem11_of_empty_orders (h : Scan.remainingOrders = []) :
  AnalyticTheorem11
```

At the parent revision the shared order lists still give 23 entries in
`remainingOrders`. Their registration and the resulting recount belong to
the joint integration.

## Reproduction

Use Lean 4.37.0-rc1. From `lean/`, regenerate and compare the numerical
certificates with `sage -python -B certificates/eighttrace/three/generate.py --check`.
The [focused replay](../certificates/eighttrace/replay/run.sh) covers the six
trace families through `SectionEightCompleteTraces`. Its working directory
contains private excerpts and should be kept separate from the joint build.

For the joint build, first check `SectionEightEisenResults` with its full
dependencies. Keep its objects and the project dependencies on `LEAN_PATH`.
The following commands build the additional public sources in import
order and check the family audits. The plan also lists external dependencies
in `lake-targets`. If needed, build those targets in the same project first.

```bash
set -eu
plan=$(mktemp -d)
driver=certificates/eighttrace/replay/focused.py
python3 -B "$driver" --after-eisen "$plan"
mkdir "$plan/lib"
export LEAN_PATH="$plan/lib:$LEAN_PATH"
ulimit -s 262144
while IFS=$'\t' read -r name root src; do
  obj="$plan/lib/${name//.//}.olean"
  mkdir -p "$(dirname "$obj")"
  lean -j2 -s65536 -R "$root" -o "$obj" "$src"
done < "$plan/modules.tsv"
python3 -B "$driver" --audit-only "$plan/audit"
```

The plan excludes the imports already checked by `SectionEightEisenResults`.
If the joint build already checks some of the additional modules, use
`modules.tsv` to register each source once. The two new classification
modules have their own `#print axioms` checks.
