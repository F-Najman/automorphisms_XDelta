# The Hecke operator at 107 on X₀(84)

From the repository's `lean/` directory, replay with `lake build Paper60.X84Hecke.Result`.
The checked-in certificates suffice. To regenerate `Data.lean`, the eleven `Row*.lean` files
and `Samples.lean`, run `sage -python certificates/x84hecke/generate.py` from the same directory.
The generator reuses the pentagonal series code in `certificates/residual/generate.py`.

* `Data` checks the weight, both congruences, positive orders and trivial character of
  eleven eta quotients. The exponents come from the small search at level 84 in
  `certificates/opusbases/explore-g7/eta_small.sage`.
* Each `Row` checks the successive Euler products through exponent 1177 with
  `Residual.etaCoeff_of_stages`. Negative exponents are checked by multiplying back.
  Lean then reads the coefficients at indices 1 through 11 and 107 times those indices.
* `Samples` calls the two matrices of coefficients A and B. It checks integral
  matrices C and Q with P = CA, PQ = 72I and CB = diag(eigen) P.
* `Result` proves that the eleven linear combinations given by the rows of C are
  a basis. For the upper bound on the dimension, it uses the canonical coordinates of
  `OpusBases.W2`, the genus 11 proof in `X0Batch.Genera` and Clifford's theorem.
  All eleven sampled indices are prime to 107, so the Fourier formula for the Hecke
  action gives the diagonal matrix directly. The eigenvalues 12, 4, 18 and −6 have
  multiplicities 6, 3, 1 and 1.

The resulting declarations in `Paper60.X84Hecke` are `trace_T` (trace 96), `ann_T`
(the product of the four linear factors vanishes as an operator), and `poly_T`
(the same identity by evaluation of an integer polynomial). All three axiom checks
give only `propext`, `Classical.choice` and `Quot.sound`.
