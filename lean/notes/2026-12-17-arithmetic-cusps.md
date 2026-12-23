# Arithmetic cusps and Remark 9.3

17 December 2026 · Paper 60 · manuscript `395e542` with local edits, label `rem:momose`

For each of the two differences $(0_i)-(0_1)$ the order is **21** in the
Galois-fixed subgroup of the arithmetic Fourier Jacobian, with the zero
fibre labelled via Fricke. The [analytic proof](2026-12-13-remark93.md)
uses eta products and Riemann–Roch. It gives the order before any reduction.

## Precisely which group and which cusps?

In the FLT companion, `ModularCurve.JH 37 delta37` is the degree-zero
Picard group of the intermediate Fourier function field over the algebraic
closure of ℚ. The coefficient action is the one defined in FLT.
`Paper60.OggPort.rationalJH` is its subgroup of fixed points.

* [The arithmetic fibres](../companions/ogg-port/CheckArithmeticCusps37.lean)
  are defined by restricting places to the field at level Γ₀(37). The two
  poles of $j$ downstairs have three places each upstairs. The difference
  of any two distinct places above the same pole has order 21. This result,
  `Cusps37.remark93`, has no embedding in its statement.
* [The rational calculation](../companions/ogg-port/CheckArithmeticCuspsRational.lean)
  uses the [Fricke action on labels](../Paper60/Yang37FibreFricke.lean).
  For $x$ in the analytic zero fibre, `zeroPlace_spec` identifies the unique
  arithmetic place whose analytic image is $W_{37}x$. It lies over Fourier
  infinity. Coefficient automorphisms preserve the order of the Laurent
  expansion there and commute with diamonds. This proves rationality
  separately for all three places. The place and its difference class
  are independent of the embedding of the constants.
* `Cusps37.remark93_rational` proves
  `addOrderOf (rationalDifference ι x y) = 21` for any distinct
  $x,y$ in the three-element zero fibre. Rationality is proved for this
  labelling only. The comparison with a separately constructed marked
  moduli scheme over ℚ remains open. No descent of Fricke as a rational
  automorphism of the Fourier model is assumed.
* [Reduction](../companions/ogg-port/CheckArithmeticCuspsReduction.lean)
  gives order 21 at every prime away from 3, 7 and 37, in particular
  at 5, 11 and 13. At 3 the triple of the reduced class has order 7.
  At 7 its sevenfold multiple has order 3. In both cases the reduced
  class has order dividing 21. The proof leaves the characteristic
  part undetermined.

## Reuse at other levels

Import `CheckArithmeticCusps` in the [FLT companion](../companions/ogg-port/README.md).
The declarations below use the namespace `Paper60.OggPort`.

| Declaration | What it provides |
| --- | --- |
| `arithmeticCuspEquiv` | Analytic cusp orbits correspond bijectively to the geometric places where $j$ has a pole. |
| `arithmeticPoint_forget_iff` | Restricting a place along the inclusion of Fourier fields agrees with forgetting the subgroup on the analytic curve. |
| `arithmeticDifference_order` | The order of any two-point difference on the arithmetic Jacobian equals its analytic order, by injectivity of Picard conorm. |
| `fourierInfinity_fixed`, `arithmeticPoint_diamond` in `CheckArithmeticCuspsRational` | The place at Fourier infinity is rational and the diamond action preserves the comparison with analytic points. |
| `reduction_preserves_order` in `CheckArithmeticCuspsReduction` | At a prime away from the level, reduction preserves the order of a class of order prime to that prime. |

This treats the level-37 item O05 in the Fourier model without importing
the full Yang presentation. It also supplies parts of O01 and O02.
[Ogg/CES](https://github.com/erenup/ogg-ces-rational-torsion/tree/720a050918451cb8af34bba19b358ba8ee392a0d/lean)
was unchanged at review. No upstream or dependency edits were needed.
The [107 outstanding cases](../certificates/eightpairs/open-jobs.csv)
in the exclusion theorem are unchanged.

## Verification

Run `bash companions/ogg-port/replay.sh PATH_TO_FLT` from the Lean directory
with the [pinned dependencies](../companions/ogg-port/README.md). The audit
discovers all four new modules by filename. For a focused replay after
preparing the companion search path, run from `companions/ogg-port/` with
a writable build directory at the front of `LEAN_PATH`.

```bash
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in CheckArithmeticCusps CheckArithmeticCusps37 CheckArithmeticCuspsRational CheckArithmeticCuspsReduction
do
  lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"
done
```

Local verification used Lean 4.37.0-rc1, mathlib `31ce06eaadf4`, TauCeti
`0f7badd622bd` and FLT `6e837e753555`. All four modules compiled and
passed kernel replay against the prepared imports. Their 20 axiom reports
use only `propext`, `Classical.choice` and `Quot.sound`. The incremental
companion check covered 1,724 reports in 511 modules, reusing earlier
builds for unchanged dependencies.
