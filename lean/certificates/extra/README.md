# Additional §7 trace certificates

The [aggregate](../../Paper60/SectionSeven/ExtraCoverage.lean) proves
`Paper60.SectionSeven.wideTrace` for 25 levels in `openX0`.
`numericalAbove200_extra` leaves 40 levels in `outstandingX0` on the
full-diamond trace or gonality branch.

## Checking the certificates

Run from `lean/` in the pinned environment.

```bash
LEAN_NUM_THREADS=3 lake build Paper60.SectionSeven.ExtraCoverage
```

To regenerate the 25 `ExtraSource*.lean` files and `ExtraCoverage.lean`
from the two local Python files and the [residual template](../residual/generate.py),
run `python3 certificates/extra/generate.py` from the same directory with SymPy
installed. The generator uses the listed eta exponents and Hecke words to
solve for a matrix and a scaled left inverse. Lean checks the resulting
data independently.

## Method

The [packed Euler product proof](../../Paper60/SectionSeven/ExtraPackedEta.lean)
evaluates truncated signed pentagonal series at B = 2⁴⁸, modulo Bᵗ for
t ≤ 7500. Each factor has at most 141 terms. In a product of at most
six factors, every coefficient has absolute value at most 141⁶ < B/2.
Adding B/2 to each digit therefore gives an ordinary nonnegative expansion
whose digits recover the coefficients exactly.

For four positive factors, `Residual.Wide.etaCoeff_of_check` reads the
coefficients directly. For six numerator factors and two denominator
factors, `Residual.Wide.etaCoeff_of_quotient` checks that the proposed
series multiplied by the denominator gives the numerator. Each digit of
the proposed series after subtracting the offset has absolute value at most
4096. Thus the product with the two factors has coefficients bounded by
4096 · 141² ≤ 141⁶. The denominator has constant term one, so equality
through the required precision determines the quotient uniquely.

At level M, Lean checks the eta modularity and cusp conditions, then
compares Hecke translates through the Sturm bound. The
[invariant subspace argument](../../Paper60/SectionSeven/ResidualMatrix.lean)
uses a scaled left inverse on Fourier coefficients to prove independence
of the k degeneracy images of the s forms at level N. Self-adjointness
bounds the ambient trace from below by k times the trace of the square of
the s × s matrix. Each lower bound below exceeds (p+1)². The final column
is the largest Fourier degree checked for the original eta forms.

| N | M | p | s | k | Lower bound | Degree |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 203 | 203 | 2 | 7 | 1 | 25 | 800 |
| 206 | 206 | 3 | 11 | 1 | 56 | 3588 |
| 207 | 69 | 2 | 4 | 1 | 13 | 160 |
| 209 | 209 | 2 | 8 | 1 | 29 | 800 |
| 215 | 215 | 2 | 8 | 1 | 28 | 968 |
| 238 | 119 | 3 | 6 | 1 | 26 | 432 |
| 242 | 121 | 3 | 4 | 2 | 20 | 396 |
| 254 | 254 | 3 | 12 | 1 | 57 | 4416 |
| 258 | 86 | 5 | 3 | 2 | 46 | 550 |
| 263 | 263 | 2 | 17 | 1 | 53 | 1936 |
| 267 | 267 | 2 | 11 | 1 | 37 | 2280 |
| 268 | 134 | 3 | 5 | 1 | 20 | 1122 |
| 278 | 278 | 3 | 8 | 1 | 27 | 4410 |
| 287 | 287 | 2 | 12 | 1 | 42 | 1680 |
| 294 | 294 | 5 | 6 | 1 | 40 | 560 |
| 296 | 296 | 3 | 6 | 1 | 31 | 2964 |
| 302 | 302 | 3 | 14 | 1 | 69 | 6612 |
| 311 | 311 | 2 | 22 | 1 | 74 | 2704 |
| 318 | 159 | 5 | 8 | 1 | 50 | 2340 |
| 319 | 319 | 2 | 10 | 1 | 32 | 1800 |
| 323 | 323 | 2 | 8 | 1 | 22 | 1800 |
| 347 | 347 | 2 | 19 | 1 | 60 | 3364 |
| 359 | 359 | 2 | 24 | 1 | 79 | 3600 |
| 366 | 366 | 5 | 11 | 1 | 69 | 4340 |
| 402 | 134 | 5 | 5 | 2 | 62 | 1870 |
