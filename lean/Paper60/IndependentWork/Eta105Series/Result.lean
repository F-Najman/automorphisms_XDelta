import Mathlib
import Paper60.EtaEulerExpansion
import Paper60.IndependentWork.Eta105Data
import Paper60.IndependentWork.Eta105Closure.Result

/-! # Stage Eta105Series: kernel-certified Laurent `q`-series for the level-105 eta forms

This module keeps **formal series** and **analytic cusp forms** apart.

* *Formal side* (`PowerSeries`/`LaurentSeries` over `ℚ`, no analysis):
  - `laurentEta e`: the formal Laurent series `q^{Σ δ r_δ / 24} ∏_{δ ∣ 105} ∏_{n ≥ 1} (1 - q^{δ n})^{r_δ}`.
    It is built from `Paper60.etaEulerFactor`, the existing eta expansion module.
  - `formLaurent i`: the recorded rational combination `Σ c · η_e` for `Paper60.Eta105Data.forms`.
  - `G i`: its formal `q`-expansion. `formLaurent_eq` shows that `formLaurent i` *is* the power
    series `G i`, so the principal parts `q⁻⁵ … q⁻¹` cancel, and `G_constantCoeff` shows that
    `a₀ = 0`.
  - `heckeT11`: the formal `T₁₁` on `q`-expansions. `hecke_formal` proves the recorded matrix
    identities on coefficients `0 … 32`. `pivot_isUnit` and `trace_Mq_sq` (= 148) complete it.
* *Certification* (independent of `Eta105Closure`'s computation): the candidate jets
  `jets` are literal data from an unverified generator. `cert` multiplies them by the
  **Euler products** `∏_k (1 - q^{δ k})` of the negative exponents and compares with the
  positive-exponent products. Each multiplication by `1 - q^m` is proved correct
  (`rep_mulOneSub`). The truncated Euler product matches `pentagonalSeries` by Mathlib's pentagonal
  number theorem (`coeff_pentagonal_fin`). Units cancel (`jet_correct`).
* *Analytic bridge* (reusing `Eta105Closure`): `qExpansion_F` identifies the `q`-expansion of the
  actual cusp form `Eta105Closure.F i ∈ S₂(Γ₀(105))` with `G i` through `q³⁵²`.
-/

namespace Paper60.IndependentWork.Eta105Series

open PowerSeries

/-- Truncation length: shifted coefficients `0, …, 357`, i.e. `q⁻⁵, …, q³⁵²`. -/
def L : ℕ := 358

theorem L_eq : L = 358 := rfl

/-! ## Literal candidate jets

`quotients` lists the 18 distinct exponent vectors (indexed by `δ = 1,3,5,7,15,21,35,105`) used in
`Paper60.Eta105Data.forms`. `jets` lists candidate coefficients `0 … 357` of `q⁵ η_e`. They are
produced by an unverified routine and *checked* by `cert_all`. -/

def quotients : List (List ℤ) := [[0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 2, 2, 0, 0, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 0, 2], [1, 0, 0, 0, 1, 1, 1, 0], [1, 0, 1, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 1, 0, 1, 0, 0, 0], [1, 0, -1, 1, 2, 0, 3, -2], [1, 0, 2, 1, 1, 0, 0, -1], [2, -1, 1, 0, 2, 1, 1, -2], [0, 2, -1, 0, 3, 0, 1, -1], [0, 0, -1, 1, 3, 1, 2, -2], [0, 0, 0, 2, 2, 0, 2, -2], [0, 1, 0, 1, 3, 0, 1, -2]]

def jets : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, -4, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, -4, 0, 0, -2, 0, 0, 1, 0, 0, -2, 0, 0, -2, 0, 0, -2, 0, 0, -4, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 4, 0, 0, 4, 0, 0, -1, 0, 0, -2, 0, 0, -6, 0, 0, 2, 0, 0, -2, 0, 0, 2, 0, 0, 2, 0, 0, -4, 0, 0, 4, 0, 0, 8, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, -4, 0, 0, 6, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, -2, 0, 0, -6, 0, 0, -2, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, -1, 0, 0, -2, 0, 0, -2, 0, 0, -4, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, -2, 0, 0, -6, 0, 0, -3, 0, 0, -2, 0, 0, -3, 0, 0, -4, 0, 0, 8, 0, 0, -2, 0, 0, -3, 0, 0, 4, 0, 0, 8, 0, 0, 0, 0, 0, -4, 0, 0, 2, 0, 0, 1, 0, 0, 8, 0, 0, -2, 0, 0, 6, 0, 0, -2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, -2, 0, 0, 2, 0, 0, -4, 0, 0, 4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, 1, 1, -1, 1, 0, 1, 2, 1, -1, 1, 1, -1, 1, -2, -1, -1, 4, 1, 1, -1, -2, -2, -1, -3, -1, 1, -2, -2, 1, 1, 0, -3, 1, 1, 2, -2, 1, -2, 2, -1, -2, 3, 0, 0, 2, -1, -3, 0, -1, 0, 3, 3, 1, 2, 0, 5, 2, 1, -3, -1, -1, 0, 1, 0, -1, 3, -2, 1, 2, -1, 0, -1, -1, 3, -1, 2, -4, 0, -2, 0, 0, 0, 2, -1, 1, -5, 1, 2, 1, -1, -4, 2, -3, -5, -1, -2, -4, -2, -1, 2, -5, -2, 0, 3, 0, 2, 5, -2, 3, 1, 0, 5, -3, -1, 2, 0, 1, -1, -3, 1, 5, 7, -1, 2, -1, -3, -1, 4, -2, 0, 5, -3, 3, -3, -1, 3, -1, 0, 1, 2, 1, -5, 3, 0, -1, -1, 4, 1, 3, 0, 1, -5, 3, 4, -1, -1, -2, 0, -1, -1, 8, -3, -4, 5, 0, -3, 1, -3, -1, -1, 0, 1, -2, -1, -1, -1, -1, -3, -5, 0, -1, -8, 3, 0, -2, -1, 3, -3, 2, -1, -5, -3, -3, -5, 3, -6, 1, 6, 3, 3, -1, 4, 0, 3, -1, -7, 4, 3, -2, -3, -3, 4, 3, -5, 2, 6, 2, 2, 2, -2, 6, 5, 1, -4, 1, 2, 0, 3, -1, 0, -6, 2, -6, 3, 0, 5, 0, 1, 10, 3, 3, -2, -3, -5, 3, 5, 0, -1, 0, 2, -5, 4, -1, -1, 0, -3, 0, -7, 1, -3, 5, -7, -2, 1, 3, 14, -8, 2, 3, 0, -1, 7, 3, 1, -2, 4, 4, 0, -8, -1, -7, -4, 4, 1, -2, 4, -10, -7, -3, -3, -4, -1, 6, 7, 0, -6, -9, 3, -1, 0, -7, 3, -4, 4, 0, -5, 2, -2, -10, 1, -2, 7, -2, 1, -3, 1, 0, 3, 3, 0, -4, -3, 6, -5, -1, -2, 3, -6, 0, 1, 8, -7],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, -2, 0, 0, -1, 0, 4, 0, -1, 2, 0, 2, 0, 2, 1, 2, -4, 0, 1, 2, -4, -2, 1, -2, -2, -2, -4, -2, -1, 2, 4, 4, -1, -2, -6, 2, -2, 2, 2, -4, 4, 8, 1, 0, 5, -4, 6, 2, 2, 2, -2, -6, -2, 2, 4, 0, -2, -2, -1, -2, -2, -4, 2, 0, 4, -2, 0, 0, 0, -8, -2, -6, -3, -2, -3, -4, 8, -2, -3, 4, 8, 0, -4, 2, 1, 8, -2, 6, -2, 0, -4, 0, 6, 0, 0, 6, 4, -4, 0, 4, 2, 0, 3, 2, -2, 2, -4, 4, 2, 2, 0, 0, 3, 0, -4, -12, -2, 4, 0, -2, -6, 6, -12, 2, -6, 0, 2, -8, 1, 4, -12, 4, 2, 0, -1, 0, -4, -10, -2, 8, 0, 4, -2, -2, 5, 8, -8, -2, 2, -6, 12, -2, 2, -2, -2, 0, 0, 16, -1, 0, 4, 0, 6, -2, 0, 12, -8, 2, 0, -12, 2, 4, 16, -2, 14, -2, 16, 0, 2, 0, -8, -16, -1, 4, -1, -8, 0, -10, -6, 0, -2, 4, -14, -2, 6, 8, 2, -2, 6, -2, 0, 4, 0, 2, -11, -16, -4, -12, 8, 8, -2, 6, -6, -4, 1, -12, -12, 2, 0, 0, 8, -12, 6, -4, 1, -4, 12, 8, -5, -4, 4, 2, -7, 4, -2, 2, 16, 4, 0, 0, 6, 0, 4, 0, 2, 2, 4, 8, 2, 6, 20, -12, -2, 6, -10, -4, -6, 8, -6, -4, -12, 12, 2, 2, -16, 12, 6, 4, -1, 12, 0, 4, 4, 2, 9, 2, -16, 8, -4, 6, -6, -2, -6, -6, 13, -12, -8, -2, -2, -12, 8, -8, -22, 0, -8, 14, -2, -8, -4, -8, -8, 4, 3, 0, 12, 8, -4, -8, 0, -2, -14, 0, -11, 6, 16, 4, 2, -8, 4, 4, -16, -4, 5, -2, -8, -8, 4, 14, 2, -4, -4, 10, 10, 2, 6, 0, 0, -8, 8, -2, -8, 8, 8, 0, -15, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, -2, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, -3, 0, 0, -1, 0, 0, 1, 0, 0, 2, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -4, 0, 0, -3, 0, 0, 1, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, -4, 0, 0, 1, 0, 0, -1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, -6, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, -3, 0, 0, 4, 0, 0, 6, 0, 0, -1, 0, 0, 8, 0, 0, -1, 0, 0, -4, 0, 0, -1, 0, 0, -3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 4, 0, 0, 1, 0, 0, -4, 0, 0, 2, 0, 0, 1, 0, 0, -1, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 2, 0, 0, 4, 0, 0, -5, 0, 0, 1, 0, 0, 2, 0, 0, -1, 0, 0, 4, 0, 0, 4, 0, 0, -1, 0, 0, -2, 0, 0, 1, 0, 0, -2, 0, 0, -6, 0, 0, 6, 0, 0, 3, 0, 0, 0, 0, 0, -6, 0, 0, 3, 0, 0, 0, 0, 0, -8, 0, 0, -2, 0, 0, -8, 0, 0, 4, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1, -1, 1, 0, 0, 1, 1, 2, -1, 0, 1, 2, -1, 1, -1, 1, -2, -1, 1, -1, -1, 0, -2, -1, -1, -2, 0, 1, 1, 2, -1, 0, 0, 0, 1, -1, 0, 2, 0, 1, 3, -1, 1, 0, 4, 1, 1, -2, -2, -1, 2, -1, 0, 0, -2, -2, 0, -1, -1, 1, 0, 1, 1, -2, -1, -3, 0, -3, 1, -1, -1, -1, 4, 0, -6, 2, 2, 0, 1, 1, 0, 1, -1, 4, 3, 2, -3, 0, 1, 1, -1, 1, 0, 1, -1, 3, 1, 1, 3, -4, -2, 0, 1, -1, 1, 2, 3, 0, 0, 4, -3, -4, -5, -1, -2, -2, -2, 1, -6, 1, -2, 4, 1, -2, 1, 3, -3, 3, -1, 1, 4, -2, -2, -5, -2, 1, 0, 2, 0, 1, 1, 1, -1, 0, 1, -5, 3, 0, 3, -5, -1, -2, 0, 5, 4, -4, 2, -1, 1, 5, 3, 2, -1, 4, 1, -2, 0, -1, 4, -2, 4, 1, 4, -1, 6, 1, 2, -6, 0, -1, -1, -7, 2, 1, -5, 0, -5, 2, -7, -4, -2, 5, 0, -3, 3, 0, -5, 1, 0, 1, -1, -1, -2, -5, -2, 3, -1, -2, 1, -4, -1, 2, -4, 0, -1, 1, 4, 3, 2, -1, 0, -2, 3, 5, -1, 0, 4, 1, -3, -2, 0, 6, 6, 4, 1, 3, 4, -1, 4, 2, 2, 1, 0, 0, -5, 3, -1, -6, 0, 3, -5, 0, -5, -2, 3, -3, -5, 6, -1, -1, -5, 1, 3, 1, -5, 5, -4, 7, -1, -2, 5, -6, -2, 0, 3, 2, -1, 2, -3, 0, 1, -3, -5, 0, 10, -8, 2, -4, -4, 0, -2, 4, 1, -3, -2, -5, 0, 0, 0, 1, 6, 3, -5, -5, -1, -4, 1, -3, -1, 6, 3, 1, 4, 6, 3, 0, -6, -3, 1, -4, 0, 0, 0, 2, 4, 1, 2, 2, 9, 5, 2, -7, 0, 2, 3, -3, 3, -6, 2, -1, -8, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, -2, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, -4, 0, 0, 6, 0, 0, 2, 0, 0, -6, 0, 0, -2, 0, 0, -8, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 5, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -6, 0, 0, 6, 0, 0, -2, 0, 0, 1, 0, 0, -2, 0, 0, 4, 0, 0, 6, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -4, 0, 0, 2, 0, 0, -2, 0, 0, -2, 0, 0, -8, 0, 0, 0, 0, 0, -4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, -1, 0, 0, 6, 0, 0, 2, 0, 0, -2, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -5, 0, 0, 0, 0, 0, -8, 0, 0, -2, 0, 0, 4, 0, 0, 4, 0, 0, -2, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 6, 0, 0, -6, 0, 0, 1, 0, 0, 4, 0, 0, -1, 0, 0, -4, 0, 0, 4, 0, 0, 10, 0, 0, -10, 0, 0, -2, 0, 0, 4, 0, 0, 2, 0, 0, 10, 0, 0, -4, 0, 0, 4, 0, 0, -8, 0, 0, -10, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -2, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 0, 1, -1, 0, 0, 1, 1, 1, 0, -3, 3, -2, -1, 0, -2, 0, -1, 1, 1, 1, 0, -1, -1, -1, 3, 0, -3, -1, 1, 2, 2, 2, 0, -1, 0, 1, 1, 0, 0, 1, -3, -1, -2, -1, 1, -2, 2, 1, -1, 1, -2, 0, -2, 1, 0, -1, 5, 2, 0, 2, -3, -1, 1, -1, -1, 0, -3, -2, 2, 0, -2, -2, 5, -1, 1, 1, 0, -1, 1, 4, -4, 2, 4, 1, 1, 3, 1, -2, -2, -4, 1, -4, 0, 4, -5, -1, 2, 2, -2, -1, -2, -3, 0, 2, -1, 2, 1, -3, -1, -3, 5, 0, 4, 0, -5, 6, 1, -3, 1, -4, 0, -1, 2, -3, 2, 2, 1, -3, -1, 4, 5, 5, -1, 2, 2, 1, -2, 0, -1, 1, 0, -5, -3, 2, -2, -4, -1, 0, 0, 1, -2, 3, -2, 1, 2, 1, -6, 1, -3, 0, -2, 3, 0, -2, 0, 1, 1, -1, 1, 0, 1, 4, -2, -5, 1, -3, -1, 0, 3, 3, 2, -1, 0, 1, 4, 1, 4, -3, -1, 2, -1, 4, 4, 2, 1, 0, 1, 1, -3, -5, -4, 1, -2, 2, 1, -3, 0, 0, -4, -1, 0, -1, 0, 2, -2, -6, -1, -3, 2, -1, 4, -2, 0, -2, 2, -4, 3, 2, 5, 2, 0, -1, 6, 0, 3, 0, -7, 1, -5, -2, 1, 1, 3, 1, 1, -3, 4, 7, 0, -1, -1, 2, -4, 2, -3, -6, -5, 2, -1, -2, 4, 0, -1, 7, -2, 0, -10, 4, 5, 0, -2, -1, 0, -4, 1, 5, 0, 5, 7, 0, 4, 1, -4, -5, 2, 3, 1, 2, -3, 1, 0, -7, 1, -1, -2, -1, -2, -4, 0, 3, 0, 6, -4, 0, 0, -2, -4, 2, 2, -2, -5, -5, 2, 5, 0, 2, 1, -1, -5, 0, 2, 1, -3, -6],
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 1, 1, 1, 1, -2, 1, -1, -1, -3, -1, 1, 2, -1, 1, 0, -2, 4, 0, 2, 1, 1, -3, 0, 0, 1, -1, -2, 0, 1, 0, -4, -3, 1, -2, 0, 2, 2, 1, 0, 3, 0, 0, 1, 3, 0, 2, -4, 1, -1, 2, 2, 0, -2, -6, 0, -1, 1, 1, -4, -4, 0, 2, -1, 0, -3, 4, 6, -1, 8, -1, -4, -1, -3, 0, 2, 0, 2, -1, 4, 1, -4, 2, 1, -1, -4, 0, -4, 2, 4, -5, 1, 2, -1, 4, 4, -1, -2, 1, -2, -6, 6, 3, 0, -6, 3, 0, -8, -2, -8, 4, -4, 1, 4, 1, 6, 0, 0, 0, -1, 4, 1, -6, 2, -2, 2, -2, 4, 1, 2, 2, 8, 2, 1, 1, 8, 3, -3, -3, -6, -1, -6, -4, 0, 7, -12, -4, 0, 0, -2, -4, -4, 0, 1, 2, -7, 2, -6, -1, 4, 7, -4, 5, -2, 0, 0, -1, 12, 0, 0, 4, 2, 0, 1, 10, -2, 0, 8, 0, 0, -3, 10, -1, -4, 1, -4, -6, -2, -3, -1, -2, 4, -4, 1, 0, -10, 3, 2, -2, 4, -4, -6, -2, 0, -9, 6, -8, 4, 2, -8, 0, 10, 2, 2, -5, 0, -1, -1, 1, -14, 3, 12, 2, 0, 1, 14, -2, 6, 3, 4, 5, 2, -5, 0, 4, -7, 4, -18, 0, 8, 2, 0, -4, 1, -2, -1, -2, 0, 3, 9, 8, -8, 0, 0, -4, -4, -2, 0, 2, 4, -4, -12, 12, -4, 0, 6, 3, -14, 1, -4, 4, -12, 0, -1, 1, -12, -3, -8, 2, 4, 2, -3, 5, 2, 7, 14, 3, 0, 0, 6, -3, 6, -6, -2, -2, 4, 6, 12, -6, -6, -3, -2, -3, 0, -10, 8, 13, 14, -1, 2, -8, -8, -1, 1, 2, 0, -2, 7, 1, -4, -13, 10, -3, -4, 0, -4, 6, 4, -4, 0, -8, -5, 14, 0, 0, 4, 0, -4, 2, -6, -2, -10, -8, -1, -1, -4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 2, -1, 2, 0, 0, -1, -1, -1, -1, 0, 1, -1, -1, 2, 0, 1, 2, 1, -1, 0, -1, 2, -1, 0, -1, -1, 0, -1, -1, 0, -2, -1, 3, 3, -1, -3, 2, -2, 1, 0, 0, 3, 3, 2, 0, -3, 3, 0, -2, -1, -2, -3, 0, 0, 0, 1, -3, 0, -1, 1, 1, 2, -1, 0, 0, -1, 4, 1, 1, -1, -1, 2, -3, 0, -1, 3, -2, -1, 2, 0, 2, -1, 1, -1, 1, -1, -2, -1, 0, 0, 0, -2, 2, -1, 1, 3, -3, 2, 1, 1, 0, 2, -1, -3, -1, -2, -2, -2, -1, 1, 3, 0, 0, -3, 0, 1, 1, 5, -1, 1, 0, -1, -5, 3, 2, 2, -1, 3, 3, 1, 1, -3, 3, 2, -1, 5, -1, -8, -6, 1, 5, -5, 3, -5, 1, -3, -3, -4, -1, -1, 1, -6, -1, 0, 1, 7, 4, 2, 3, -2, -1, 7, -1, 2, -1, -3, 2, 2, 1, -1, 4, -3, -4, 1, 4, 3, -3, 9, -1, 1, -6, 1, -2, -5, 1, -1, -3, -5, 1, -1, -1, 6, 3, 0, -2, -1, 3, -5, 2, -2, -9, 3, -1, -1, -1, -5, -1, 8, 5, -3, -5, 6, -4, 6, -1, -3, 8, 9, 6, 1, -5, 6, -3, -5, -2, -6, -2, 4, 0, -2, 2, -8, 1, -4, 1, 0, 4, -3, 3, 1, -2, 2, 2, -1, 0, 5, 4, 1, 6, -3, 3, -6, -7, -3, 1, 3, 0, -1, 8, 1, -3, 4, -3, -9, 2, -3, 4, -1, -1, -2, 1, -3, -2, -5, 1, -6, -8, 5, 3, -2, -3, 1, -1, 2, 2, 2, 2, 6, 0, -1, -3, 12, 4, 3, -2, 6, -6, -1, -3, 3, 4, -1, 0, 3, 0, 6, 1, -5, -5, 0, -3, -1, 0, 4, 2, 3, 2, 0, -6, -1, 2, -5, -6, 9, -3, 1, -8, -4, 1, 0, 4, -5, 6, -5, -1, -8, 3, -6, -8, 0, 6, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, 0, 3, 1, -1, -4, 1, -2, 0, -1, -1, 2, -1, 4, -1, 0, 4, 0, -3, 1, 2, -1, 0, -2, 1, 0, -5, 4, -2, 0, -1, -10, -4, 2, 3, 10, 0, 4, 4, 1, 0, 8, 1, -7, -1, -2, 2, -10, 1, -4, 0, -4, 2, -4, 1, -2, 0, 0, 7, -2, -4, 12, -2, 0, 0, -8, 3, 10, 10, -1, -4, 0, -2, 0, -1, 1, -10, 12, 0, 2, -4, 2, -12, -6, -1, 0, 0, 0, -8, 4, 5, 2, 7, -4, -1, 6, 2, -16, -6, 0, 10, -12, 1, 14, 4, 10, 0, 2, 4, 0, 2, -2, 4, 0, -3, 5, 2, -10, 0, 1, 0, -8, 3, -4, 2, -12, -4, 0, -12, -1, 6, -6, 0, -4, 0, -8, 8, 8, -1, -2, -10, 7, 10, 22, 1, -8, 12, 2, 0, 0, -2, 14, 0, 10, -5, 0, -1, -4, -10, 4, -12, 0, 0, -9, -2, 4, -4, -18, -2, 0, 4, 4, 6, 20, -1, -10, 0, 2, 0, -10, 0, -8, -8, 0, -4, 16, -7, 2, -2, 2, 7, 6, 4, -8, 3, -12, -6, 0, 2, 10, 16, 0, 2, -16, 0, 20, 10, 8, 12, 4, -3, 0, -14, -10, 4, -4, -10, 8, 0, 1, -2, -20, 4, 6, 0, 0, -6, -6, 2, 8, 4, 0, 0, -16, 1, -14, -5, -1, 2, -7, 10, -8, 0, -12, -1, 12, 0, 0, 8, -2, -17, 18, 4, 0, 2, -2, 12, 16, 12, -10, 0, 6, -12, 14, 1, 16, -2, 0, 6, -4, 0, 6, 4, 0, 0, -6, 8, -12, 8, -4, -8, 0, -5, -13, 2, -2, -10, 6, -7, -4, -30, 4, -22, 0, 1, 0, 8, -6, -4, -2, -2, 28, 0, 16, 0, -24, 6, 26, -14, 0, 0, -2, -10, 8, 7, 12, 0, 8, -1, -2, 4, -14, 30, 0, -4, 12, -12, -10, 0, 12, 0, -14, 9, -2, -2, 0, -4, 0, 12, 0, 18, -28, -2, -2, 0, 2, 20],
  [0, 0, 1, -1, -1, 0, 0, 2, -1, -1, 1, 1, 3, -2, -4, 1, -1, 3, 0, -3, 2, 0, 4, -3, -5, 1, -3, 6, 0, -3, 3, 1, 7, -3, -6, 2, -3, 5, 3, -6, 3, -2, 3, -3, -4, -1, -7, 3, 2, 3, 2, 3, 3, -5, -1, -2, -1, 3, 5, 1, 2, 10, -3, -9, -5, -5, -8, -1, 4, 7, 1, 10, -7, -10, 8, -3, 1, -5, 12, 2, 1, 15, -12, -5, 6, -8, -5, -5, 7, 5, -1, 1, -17, -3, 16, -6, -9, -11, 17, 13, 0, 14, -24, -3, 8, -11, -9, 2, 13, 17, -4, 13, -10, -11, 10, -1, -13, -4, 23, -5, 2, 4, -21, -3, 9, -3, -6, 4, 7, -3, 0, -3, -2, 2, 14, 4, 0, 8, 14, -23, 7, -12, -18, 4, -17, 0, -26, 9, 6, 15, -4, -7, 5, -14, 12, 8, 6, 3, 21, 5, -1, 25, -2, -5, -17, -2, 6, 5, -12, -6, -10, -19, 5, -8, 30, 3, 32, -17, -14, -3, 3, 25, -27, 8, -13, -5, 42, 0, -22, -1, -15, -17, 18, -15, -4, 7, -25, -28, 4, 27, -2, -2, -14, 8, -9, 0, 23, -5, -14, 36, -16, -1, 50, 21, 13, -4, 2, 11, -24, -17, 9, -42, -7, 35, -27, 3, 14, 7, -27, -9, -1, -3, 57, -1, -4, 15, 7, 6, -1, -28, 19, -10, 27, 14, -81, 18, -62, 3, -9, -22, 6, -62, 65, 13, 7, 2, -14, 17, -36, 25, 31, 26, 2, 30, -38, -3, 37, 30, -16, -51, 0, -5, 64, -29, 3, -8, -33, -10, 2, -1, 18, 85, -26, -47, -3, 10, 74, -45, 15, -37, 1, 60, 18, -8, 0, -30, -74, 5, -22, 6, 18, -72, -88, 8, 19, -13, 13, -21, 15, 47, -1, 67, -1, -15, 56, -29, -30, 57, 50, 27, -8, 6, 0, -43, 4, 13, -66, -8, 76, -57, -8, 43, -3, 2, 42, -9, 32, 67, -15, -17, 24, -26, -55, 19, -45, 24, -25, 46, -1, -117, 15, -132, -16, 13, -46, 11, -101, 63],
  [0, 0, 1, -1, -1, 0, 0, -1, 2, 2, 1, 1, -3, 1, -1, -2, -4, 0, 0, 3, -1, 3, 4, -6, 1, 1, 3, 6, 0, -9, 3, 1, -2, 3, -3, 2, -3, -4, -3, -6, -3, -11, -3, 9, 23, 2, 11, -3, 2, 3, -4, -3, -3, 10, -7, -5, 2, 3, -19, 7, -4, -2, 3, -9, -11, 7, -2, -1, 4, 4, 4, 16, 5, -10, -22, 3, 7, 4, 12, 8, 4, -3, 12, 7, 3, -2, -23, -11, 13, -10, 2, -17, -5, -9, 16, -9, 6, 1, -1, 1, 6, 8, 0, 0, -10, -8, -9, -4, -5, -1, -4, 13, -4, -8, 31, 5, 11, -4, 17, 13, -4, 16, -3, 9, -6, -9, 9, -2, -35, 3, 0, 3, -14, 5, -16, 10, -18, 20, 2, -41, 10, -6, -12, -14, -29, 3, -11, 15, 18, 36, 2, -1, 14, 4, 24, 8, -21, 15, 39, -19, -7, -11, 22, -11, 25, -11, 0, 14, -30, -18, 5, -25, -13, 16, -3, 3, 50, -23, -26, -21, -3, 31, -33, 14, 17, 1, 18, -6, 8, 5, -21, -23, 18, -21, -4, 13, -16, -55, -2, 39, -8, 7, -14, 2, 3, 3, -1, 13, -8, 18, -4, -1, 26, 21, 1, -10, 47, 17, 0, 1, 3, -30, -7, 23, -27, 3, 23, -5, 3, 15, 2, 9, 39, -37, -16, 9, -26, -24, 5, -34, 16, -10, 9, 20, -78, 6, -74, 6, -18, 8, 0, -62, 11, 25, 49, -1, 4, 17, -36, 31, 13, 5, 2, 48, 16, -9, 55, 30, -10, -39, -12, 19, 40, -23, -15, -2, -27, -22, 8, 35, 15, 133, -32, -35, -21, -2, 53, -21, 21, -19, -5, 42, -30, -11, -9, -30, -77, -31, -22, 0, 12, -102, -64, -22, 73, -16, -5, -27, 33, 17, 11, 73, 5, -33, 83, -35, -54, 39, 62, 9, -17, 12, 12, -43, 13, 13, -30, -14, 94, -30, -8, 49, -3, -4, -3, -9, 56, 61, -21, -29, 36, -17, -49, 16, -51, 24, -31, 46, 35, -99, 27, -108, -16, 7, -52, 17, -122, 93],
  [1, -2, -1, 3, -1, 0, 4, -2, -5, 4, -5, -1, 9, -5, -2, 5, 0, 0, 7, -9, -5, 4, -5, 6, 6, 0, -9, -4, -1, 6, 10, -2, -7, -9, 9, 1, 2, -1, -3, -3, 9, 11, 0, 12, -26, -18, -4, 9, 6, 7, -2, -18, 23, -1, 0, -3, -2, 0, -4, 11, -10, 27, -9, -21, 5, 8, 8, 8, 2, -32, 11, 2, -24, -7, 25, -9, -3, 14, -7, 24, 2, -24, -36, 17, 10, 2, 23, -30, 29, 16, 11, -19, 11, 5, -43, 30, -18, 26, -2, -45, -27, -2, 33, 7, 7, -19, -2, 28, 1, -28, -2, 14, -7, -4, 38, 43, -11, 5, -66, -10, 15, 4, 0, -15, 11, -24, 35, -48, 14, 56, -51, -9, 15, 45, 4, -1, -10, -68, 29, 53, -16, 11, 33, -13, -16, -16, -1, 5, 10, -93, 4, 46, -14, 26, -52, -29, -1, 54, -42, 15, 58, -22, 65, -59, -4, 62, 7, -44, -25, 85, 13, 15, -13, -34, -46, 20, -23, -57, 3, 39, 2, -85, 45, 23, 43, -22, -12, -3, 55, 48, -43, 8, -104, 73, 19, -10, 10, 25, 51, -164, 65, -7, -25, 7, -102, -12, -5, 100, 10, -21, -30, 13, 58, 36, -23, -5, -11, -70, 12, 114, 61, 9, 49, -97, 33, 49, -43, 23, -121, -45, -56, 80, -75, -20, 150, -202, 50, 92, 38, 43, -58, 24, -99, -25, 150, -24, 6, 51, -9, -64, 14, 101, -72, -54, -157, -49, 112, -23, 71, -73, 8, -44, 113, -30, -104, 136, -91, 86, -43, 75, 121, -36, -46, -49, 146, 104, -40, 39, 4, -146, 157, -88, -267, 6, 114, 41, -121, 96, -51, 15, -28, -110, 27, 134, 66, -56, 77, -216, 223, 42, -153, -24, 10, 168, -253, 145, -13, -47, -6, -272, -65, -64, 159, 85, -86, -128, 116, 162, 9, 38, -19, 66, -55, 58, 234, 112, -3, 91, -206, 30, 105, 45, 99, -233, 37, -138, 19, -207, -114, 303, -466, 44, 205, 59, 90, -71, 61, -283, -98, 299, -99, 41, 315, -103, -166, 40, 194, -65],
  [0, 0, 0, 0, 1, 0, 0, -2, 0, 1, -1, 0, -2, 2, 2, -1, 1, -4, 2, 2, -2, 1, -2, 4, 4, 0, 2, -6, -2, 5, -2, -2, -6, 2, 3, -1, 0, -4, -2, 4, -2, -3, -2, 6, 4, 1, 5, -2, -4, 2, 0, -2, -2, 2, 0, 0, 4, 0, -4, -5, -2, -6, 8, 10, 1, 2, 8, -2, -2, -5, -1, -3, 4, 4, -9, 2, 6, 4, -12, -4, -1, -14, 8, 2, -5, 4, 1, 6, -8, -2, 3, -6, 2, 0, -8, 4, 11, 10, -12, -8, 2, -5, 18, 0, 7, 7, 1, 2, -8, -10, 2, -8, 12, 4, -5, 4, 5, 2, -6, -4, -4, 0, 14, 8, -4, 3, 1, 4, -4, 2, 2, -5, -8, -6, -17, 0, -8, 2, -8, -2, -5, 2, 6, 8, 8, 2, 4, -8, 4, -13, 0, 12, 0, 2, -2, 4, -5, -2, -14, -8, -4, -6, 16, 6, 8, 1, -7, 4, 14, 0, 4, 18, -10, 6, -19, -4, 9, 10, 0, 11, -2, 0, 12, -10, 6, 0, -24, -4, 4, -2, 3, -6, -6, -2, 2, 4, 11, -10, -14, 6, -4, 7, 4, -14, 22, 0, -10, 6, 4, -2, 14, -16, -22, -12, 3, -2, 7, -2, 10, 14, -2, 21, 0, -2, 6, -12, 13, -10, 32, 10, -2, -16, -20, 8, -10, -2, -15, -24, -10, 13, -13, -16, -4, -10, 11, -10, 14, -8, 16, 2, 0, 12, -46, 14, 8, -9, 16, 2, 16, -2, 1, 5, 4, -8, 20, -6, 3, 0, 16, 6, -2, 8, -16, 46, -13, -3, 26, -8, 10, 24, -13, -4, 6, 14, -4, -6, -17, 2, -24, 8, 7, -34, -20, -10, 1, 4, 6, 0, -18, 0, 6, 28, -10, -20, 25, -6, 6, 2, -4, -2, 8, -23, -12, 6, 8, 16, -20, -6, -26, 4, -2, 10, 20, 2, -1, 0, 23, 0, -2, 25, -4, -6, -16, 14, -16, -6, -48, -14, 18, -4, -3, -2, 14, -40, 8, -6, -9, -4, 0, 2, -6, 40, -22, 6, 2, 2, -19, -16],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 2, 0, -1, 0, -1, 0, 0, -2, 0, -1, 2, -1, 0, 0, -2, 1, -1, -2, 1, 0, 2, -2, -1, 1, -2, 0, 0, -2, 2, -1, 1, -2, 1, 0, -2, 2, -1, 0, 2, 4, 2, -2, 0, 1, 3, 0, 2, -2, 2, 6, 2, 1, 2, -2, -2, 0, 2, -1, -1, 8, -4, -2, 2, -2, 2, -6, 4, 0, 2, 8, -9, 0, 3, -4, -6, 2, 4, 3, 0, 0, -12, -2, 0, -4, -3, -6, 2, 4, 1, 6, -10, 1, 4, -3, -8, 6, 2, 2, -3, 4, 1, 0, -1, -2, -10, -2, 4, -2, -2, 2, -10, -2, 3, -5, -11, 12, 3, 4, 0, -6, -5, -2, -6, 1, -2, 10, 6, 0, 5, -12, -7, 2, -2, 0, -15, 10, -2, 9, -4, -2, 6, -2, 4, 10, 11, -2, 4, 6, 4, 18, 12, 1, 2, 4, 4, 16, 3, 8, -7, -10, 0, -6, 1, -3, 36, -10, 4, 10, 3, 12, -19, 0, -4, 2, 20, -1, 2, 4, -8, -26, 8, -4, 0, 2, -7, -40, -4, 8, -6, 5, -15, -7, 2, 6, 12, -16, -4, 10, -4, -24, 31, -2, -8, -2, 13, 10, -4, -10, 0, -28, -5, -5, -18, -8, 15, -8, -6, -14, -10, -22, 28, 0, 0, 4, -7, -10, 4, -30, 9, -4, 26, -3, -19, 12, -36, -12, -10, -14, 3, -42, 23, 6, 8, 0, 14, 12, -2, 4, 26, 31, 12, 10, -18, 12, 46, 38, -5, -26, 6, 4, 48, 2, 22, -14, -12, -12, 8, -14, -4, 96, -26, -4, 12, 7, 37, -38, 6, -16, 12, 26, 6, 6, 11, -16, -61, 18, -4, 14, 10, -24, -90, 2, -14, -10, 16, -31, -7, 28, 7, 36, -14, 4, 27, -10, -64, 54, 8, -2, -7, 32, 21, -18, -9, -2, -56, -10, -4, -19, -22, 34, -26, 0, 9, -26, -38, 58, 15, 12, 6, -31, -31, 6, -62, 12, -18, 50, -15, -14, 18, -82, -33, 4, -10, 4, -101, 28],
  [0, 1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 1, 2, -1, 0, 0, 0, 0, 0, -4, 2, 0, 0, 0, 0, 2, -2, 1, 2, 0, 0, 0, 2, 0, -2, -4, 0, 0, 0, -6, -4, -1, -2, 1, 0, 0, -4, -4, 0, 4, -2, 0, 0, -4, 12, -2, 2, -1, 2, 0, 6, 8, -2, 0, 2, -4, 0, 1, 8, 6, 4, 1, -2, -2, 4, -12, 4, 4, 0, 4, 4, 6, -2, 4, -12, 2, 2, 2, -2, -8, -6, -8, 2, 0, -4, -4, -12, -1, -8, -6, 4, -2, -4, 2, -4, 12, -4, 4, 0, 6, 12, -6, 2, -4, -12, -4, -2, 10, 0, 8, 6, -8, -4, 6, -16, 8, 12, 1, -8, 12, -6, 2, 6, -3, 4, 12, 8, 3, -12, -10, -10, 6, 2, 8, -18, 8, 0, -9, -2, 8, -12, -11, -10, -6, 14, -4, 12, -2, 4, 48, 2, -3, -4, -4, -8, 6, 30, -7, 12, 6, -8, -12, 2, 0, 30, -10, -2, -8, 6, 16, -24, 19, 8, 6, 12, 4, 24, -6, 4, -42, -6, -4, 6, 2, -40, -18, -26, 3, 12, -8, -14, -60, -4, 4, -18, -12, 6, -14, 4, -24, 18, -11, 6, -12, 22, 28, -36, 5, 4, -36, 16, -12, 32, 7, 36, 6, -22, -2, 0, -48, 12, 54, 2, 8, 24, -2, 32, 17, -4, 16, 12, 14, 12, -12, -24, -20, 24, 4, -16, -60, 24, 21, -26, -1, 32, 0, -30, -22, -12, 38, -8, 48, -2, -19, 132, 24, -32, -11, -4, -24, 42, 66, -8, 6, 16, -12, -36, 14, 14, 66, -22, -15, -20, -4, 36, -72, 32, 15, 0, 28, 12, 66, -28, -9, -102, -8, -32, 16, -8, -88, -24, -47, 6, 0, -24, -20, -156, -13, -10, -42, -20, 24, -32, 10, -48, 54, -18, 8, 12, 54, 40, -84, 24, -7, -72, 0, -40, 70, -2, 64, 24, -28, -10, 30, -116, 20, 120, 11, -6, 60],
  [1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 1, -1, -2, 0, 1, 3, 0, 1, 4, 2, 0, 0, -3, 0, 0, -4, 2, -3, 0, -3, 0, 0, -4, -4, 3, 0, 0, 0, 0, 1, 4, 3, 3, 0, 0, -6, 2, 4, -2, -6, 0, 0, 3, 0, -2, 2, -4, 11, 0, 5, 4, -4, 2, 6, -2, 0, 0, 6, 0, -3, -4, -8, 0, 2, 1, -3, -6, -7, -8, 0, -1, -1, -5, 0, 5, 2, 0, -16, -8, -3, 2, 8, 11, 7, 2, 4, 2, -2, 0, 5, -7, 12, -12, 8, -7, 6, 16, -7, -2, 6, -4, 3, 6, 0, 0, 14, 6, 7, 4, 6, -3, 0, -1, 7, 4, -2, -4, -43, 0, -7, -15, 2, 16, -12, -3, 7, -24, -14, 0, 4, 5, -8, 14, -1, -6, 6, -4, -4, 16, 0, -12, -10, 7, -16, -18, -5, 0, 32, 4, -3, 12, -12, 23, -14, 6, 5, -8, 21, 10, 8, 7, 12, 62, -4, 0, -20, -20, -7, 6, 4, -8, 2, -20, -12, 0, -9, 4, -26, -2, 16, 12, 0, -14, -22, -4, -15, 32, 47, 0, -20, 15, 6, -71, 6, 3, -14, 26, -25, 8, -9, 20, 56, -14, 12, -16, -7, 2, 46, -8, 0, 22, 5, 6, 36, 17, -2, 0, -35, 18, 22, -16, -20, -144, 7, 2, -28, 14, 20, -32, -25, 7, -76, -60, -16, 43, 20, -36, 49, -4, 3, 30, 6, -43, 40, 7, -3, -24, 28, 0, -30, -17, 0, 78, 15, -14, 22, -14, 101, -14, 15, 36, -28, 55, 8, 48, 14, 50, 128, -8, -21, -46, -50, -35, -18, 15, -18, 2, -39, -30, -14, -13, 18, -46, -20, 14, 18, 0, -45, -58, -19, -28, 44, 143, 14, -40, 34, 16, -124, 22, -30, -28, 56, -92, 40, -34, 17, 124, -42, 0, -46, -26, -5, 145, -28, 7, 34, 8, 63, 36, 37, -40, 0, -83, 43, 16, -25, -34, -362, 14, 40, -103, 2, 120, -48, -45, 21, -140, -133, -30, 56, 41, -82, 98, 5, 46]]

open Eta105Closure (rOf ord24 ordA steps D105 euler stepProduct)

/-! ## The exact formal objects -/

/-- The integral power series `q^{ordA e} ∏_{δ ∣ 105} ∏_{n ≥ 1} (1 - q^{δ n})^{r_δ}`, that is
`q⁵ · η_e` as a *formal* series (`Paper60.etaEulerSeries`). -/
noncomputable def etaSeries (e : List ℤ) : PowerSeries ℤ :=
  Paper60.etaEulerSeries 105 (rOf e) (ordA e)

/-- The *formal Laurent series* `q^{(Σ δ r_δ)/24} ∏_{δ ∣ 105} ∏_{n ≥ 1} (1 - q^{δ n})^{r_δ}` of the
eta quotient `η_e = ∏ η(δτ)^{r_δ}`. Divisibility of `Σ δ r_δ` by 24 is part of `quot_facts`. -/
noncomputable def laurentEta (e : List ℤ) : LaurentSeries ℚ :=
  HahnSeries.single (ord24 e / 24) 1 *
    HahnSeries.ofPowerSeries ℤ ℚ
      ((∏ δ ∈ (105 : ℕ).divisors, Paper60.etaEulerFactor δ (rOf e δ)).map (Int.castRingHom ℚ))

/-- The thirteen recorded combinations, unchanged from `Paper60.Eta105Data`. -/
def forms : List (List (ℚ × List ℤ)) := Paper60.Eta105Data.forms

/-- The formal Laurent series of the `i`-th recorded combination `Σ c · η_e`. -/
noncomputable def formLaurent (i : ℕ) : LaurentSeries ℚ :=
  ((forms.getD i []).map fun t ↦ HahnSeries.C t.1 * laurentEta t.2).sum

/-- `q⁵ · Σ c · η_e` as a formal power series. -/
noncomputable def shiftedSeries (ts : List (ℚ × List ℤ)) : PowerSeries ℚ :=
  (ts.map fun t ↦ PowerSeries.C t.1 * (etaSeries t.2).map (Int.castRingHom ℚ)).sum

noncomputable def shifted (i : ℕ) : PowerSeries ℚ := shiftedSeries (forms.getD i [])

/-- The formal `q`-expansion `Σ_{n ≥ 0} a_n qⁿ` of the `i`-th combination. -/
noncomputable def G (i : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n ↦ coeff (n + 5) (shifted i)

/-- The formal action of `T₁₁` on `q`-expansions in weight 2 with trivial character (`11 ∤ 105`):
`a_n(T₁₁ f) = a_{11n}(f) + 11 a_{n/11}(f)`, the second term only when `11 ∣ n`. -/
noncomputable def heckeT11 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ coeff (11 * n) f + if 11 ∣ n then 11 * coeff (n / 11) f else 0

/-- The recorded `T₁₁` matrix (row convention `T F_i = Σ_j M i j F_j`). -/
def Mq : Matrix (Fin 13) (Fin 13) ℚ :=
  Matrix.of fun i j ↦ (Paper60.Eta105Data.actionRows.getD i []).getD j 0

theorem Mq_eq_closure : Mq = Eta105Closure.Mq := rfl

/-! ## Computation: multiplication by `1 - q^m` on truncated jets -/

abbrev Jet := List ℤ

/-- Multiplication by `1 - q^m`, truncated to the length of the input. -/
def mulOneSub (m : ℕ) (a : Jet) : Jet := List.zipWith (· - ·) a (List.replicate m 0 ++ a)

def mulAll (ms : List ℕ) (a : Jet) : Jet := ms.foldl (fun a m ↦ mulOneSub m a) a

/-- The exponents `δ, 2δ, …` with `kδ < L`: the factors of the truncated Euler product at `δ`. -/
def eulerMs (d : ℕ) : List ℕ := (List.range ((L - 1) / d)).map fun k ↦ d * (k + 1)

/-- Apply the Euler products of the steps whose sign is `b`. -/
def applySteps (b : Bool) : List (ℕ × Bool) → Jet → Jet
  | [], a => a
  | (d, c) :: ds, a => applySteps b ds (if c = b then mulAll (eulerMs d) a else a)

def mono (a : ℕ) : Jet := (List.range L).map fun n ↦ if n = a then 1 else 0

/-- The certificate: `c · ∏_{r_δ < 0} E_δ^{|r_δ|} ≡ q^{ordA} · ∏_{r_δ > 0} E_δ^{r_δ}` mod `q^L`. -/
def cert (e : List ℤ) (c : Jet) : Bool :=
  e.length == 8 && c.length == L &&
    applySteps false (steps e) c == applySteps true (steps e) (mono (ordA e))

def jetFor (e : List ℤ) : Jet := jets.getD (quotients.idxOf e) []

/-! ## Correctness of the computation -/

/-- `a` has length `L` and lists the coefficients `0 … L-1` of `p`. -/
def rep (a : Jet) (p : PowerSeries ℤ) : Prop := a.length = L ∧ ∀ n < L, a.getD n 0 = coeff n p

theorem getD_replicate_append (m : ℕ) (a : Jet) (n : ℕ) :
    (List.replicate m (0 : ℤ) ++ a).getD n 0 = if m ≤ n then a.getD (n - m) 0 else 0 := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_right (by simpa using h), List.length_replicate,
      List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate_of_lt (by omega)]
    simp

theorem getD_mulOneSub (m : ℕ) (a : Jet) {n : ℕ} (hn : n < a.length) :
    (mulOneSub m a).getD n 0 = a.getD n 0 - (if m ≤ n then a.getD (n - m) 0 else 0) := by
  have h2 : n < (List.replicate m (0 : ℤ) ++ a).length := by simp; omega
  have h3 : n < (mulOneSub m a).length := by simp [mulOneSub]; omega
  rw [List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ hn, ← getD_replicate_append,
    List.getD_eq_getElem _ _ h2]
  simp [mulOneSub, List.getElem_zipWith]

theorem rep_mulOneSub {a : Jet} {p : PowerSeries ℤ} (h : rep a p) (m : ℕ) :
    rep (mulOneSub m a) ((1 - X ^ m) * p) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simp only [mulOneSub, List.length_zipWith, List.length_append, List.length_replicate, hl]
    omega
  rw [getD_mulOneSub m a (hl ▸ hn), sub_mul, one_mul, map_sub, coeff_X_pow_mul', hc n hn]
  split_ifs with h
  · rw [hc (n - m) (by omega)]
  · rfl

theorem rep_mulAll : ∀ (ms : List ℕ) {a : Jet} {p : PowerSeries ℤ}, rep a p →
    rep (mulAll ms a) ((ms.map fun m ↦ (1 - X ^ m : PowerSeries ℤ)).prod * p)
  | [], a, p, h => by simpa [mulAll] using h
  | m :: ms, a, p, h => by
    have := rep_mulAll ms (rep_mulOneSub h m)
    simp only [mulAll, List.foldl_cons] at this ⊢
    rw [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm]
    exact this

theorem listProd_range {M : Type*} [CommMonoid M] (f : ℕ → M) (K : ℕ) :
    ((List.range K).map f).prod = ∏ k ∈ Finset.range K, f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

/-- Factors `1 - q^{k+1}` with `k ≥ K` do not affect the coefficient of `q^j` for `j ≤ K`. -/
theorem coeff_prod_stable (j : ℕ) (t : Finset ℕ) (K : ℕ) (hjK : j ≤ K)
    (ht : Finset.range K ⊆ t) :
    coeff j (∏ k ∈ t, (1 - X ^ (k + 1) : PowerSeries ℤ)) =
      coeff j (∏ k ∈ Finset.range K, (1 - X ^ (k + 1) : PowerSeries ℤ)) := by
  rw [← Finset.prod_sdiff ht]
  have hrest : trunc (j + 1) (∏ k ∈ t \ Finset.range K, (1 - X ^ (k + 1) : PowerSeries ℤ)) =
      trunc (j + 1) 1 := by
    apply Finset.prod_induction _ (fun q ↦ trunc (j + 1) q = trunc (j + 1) (1 : PowerSeries ℤ))
    · intro a b ha hb
      have := trunc_mul_eq_of_trunc_eq ha hb
      rwa [one_mul] at this
    · rfl
    · intro k hk
      have hk' : K ≤ k := by simpa using (Finset.mem_sdiff.mp hk).2
      rw [trunc_eq_trunc_iff]
      intro n hn
      rw [map_sub, coeff_X_pow, if_neg (by omega), sub_zero]
  have := trunc_mul_eq_of_trunc_eq hrest
    (rfl : trunc (j + 1) (∏ k ∈ Finset.range K, (1 - X ^ (k + 1) : PowerSeries ℤ)) = _)
  rw [one_mul] at this
  exact coeff_eq_of_trunc_eq this (Nat.lt_succ_self j)

/-- **Euler's pentagonal theorem, truncated**: the coefficient of `q^j` in `∏_{n ≥ 1} (1 - qⁿ)`
equals that of the finite product `∏_{n ≤ K} (1 - qⁿ)` when `j ≤ K` (from Mathlib's
`coeff_prod_one_sub_X_pow_eventually_eq`). -/
theorem coeff_pentagonal_fin {j K : ℕ} (hjK : j ≤ K) :
    coeff j (pentagonalSeries ℤ) =
      coeff j (∏ k ∈ Finset.range K, (1 - X ^ (k + 1) : PowerSeries ℤ)) := by
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ j)
  rw [← hs0 (s0 ∪ Finset.range K) Finset.subset_union_left]
  exact coeff_prod_stable j _ K hjK Finset.subset_union_right

theorem eulerMs_prod (d : ℕ) (hd : d ≠ 0) :
    ((eulerMs d).map fun m ↦ (1 - X ^ m : PowerSeries ℤ)).prod =
      expand d hd (∏ k ∈ Finset.range ((L - 1) / d), (1 - X ^ (k + 1) : PowerSeries ℤ)) := by
  rw [eulerMs, List.map_map, listProd_range, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [expand_X, pow_mul]

/-- The truncated Euler product at `δ = d` agrees with `E_d = ∏ (1 - q^{dn})` modulo `q^L`. -/
theorem trunc_eulerMs (d : ℕ) (hd : d ≠ 0) :
    trunc L ((eulerMs d).map fun m ↦ (1 - X ^ m : PowerSeries ℤ)).prod = trunc L (euler d) := by
  rw [trunc_eq_trunc_iff]
  intro n hn
  rw [eulerMs_prod d hd, euler, dif_neg hd, coeff_expand, coeff_expand]
  split_ifs with h
  · rw [coeff_pentagonal_fin (Nat.div_le_div_right (show n ≤ L - 1 by omega))]
  · rfl

theorem rep_of_trunc {a : Jet} {p q : PowerSeries ℤ} (h : rep a p) (hpq : trunc L p = trunc L q) :
    rep a q :=
  ⟨h.1, fun n hn ↦ (h.2 n hn).trans (coeff_eq_of_trunc_eq hpq hn)⟩

theorem rep_eulerMul {d : ℕ} (hd : d ≠ 0) {a : Jet} {p : PowerSeries ℤ} (h : rep a p) :
    rep (mulAll (eulerMs d) a) (euler d * p) :=
  rep_of_trunc (rep_mulAll _ h) (trunc_mul_eq_of_trunc_eq (trunc_eulerMs d hd) rfl)

/-- The product of the Euler series of the steps with sign `b`. -/
noncomputable def partProd (b : Bool) : List (ℕ × Bool) → PowerSeries ℤ
  | [] => 1
  | (d, c) :: ds => (if c = b then euler d else 1) * partProd b ds

theorem rep_applySteps (b : Bool) : ∀ (ds : List (ℕ × Bool)), (∀ s ∈ ds, s.1 ≠ 0) →
    ∀ {a : Jet} {p : PowerSeries ℤ}, rep a p → rep (applySteps b ds a) (partProd b ds * p)
  | [], _, a, p, h => by simpa [applySteps, partProd] using h
  | (d, c) :: ds, hds, a, p, h => by
    have hd : d ≠ 0 := hds (d, c) (by simp)
    have hds' : ∀ s ∈ ds, s.1 ≠ 0 := fun s hs ↦ hds s (by simp [hs])
    simp only [applySteps, partProd]
    by_cases hc : c = b
    · rw [if_pos hc, if_pos hc]
      have := rep_applySteps b ds hds' (rep_eulerMul hd h)
      rwa [mul_assoc, mul_left_comm]
    · rw [if_neg hc, if_neg hc, one_mul]
      exact rep_applySteps b ds hds' h

theorem euler_mul_inv (d : ℕ) : euler d * (euler d).invOfUnit 1 = 1 := by
  apply mul_invOfUnit
  unfold euler
  split_ifs <;> simp [constantCoeff_expand]

theorem stepProduct_mul_partProd : ∀ (ds : List (ℕ × Bool)) (p : PowerSeries ℤ),
    stepProduct ds p * partProd false ds = partProd true ds * p
  | [], p => by simp [stepProduct, partProd]
  | (d, true) :: ds, p => by
    have := stepProduct_mul_partProd ds (euler d * p)
    simp only [stepProduct, partProd, Bool.true_eq_false, ↓reduceIte, one_mul]
    rw [this]
    ring
  | (d, false) :: ds, p => by
    have := stepProduct_mul_partProd ds ((euler d).invOfUnit 1 * p)
    simp only [stepProduct, partProd, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [show stepProduct ds ((euler d).invOfUnit 1 * p) * (euler d * partProd false ds) =
      euler d * (stepProduct ds ((euler d).invOfUnit 1 * p) * partProd false ds) by ring, this]
    linear_combination (partProd true ds * p) * euler_mul_inv d

theorem isUnit_partProd (b : Bool) : ∀ ds, IsUnit (partProd b ds)
  | [] => isUnit_one
  | (d, c) :: ds => by
    simp only [partProd]
    refine IsUnit.mul ?_ (isUnit_partProd b ds)
    split_ifs
    · exact ⟨⟨_, _, euler_mul_inv d, by rw [mul_comm]; exact euler_mul_inv d⟩, rfl⟩
    · exact isUnit_one

theorem steps_ne_zero (e : List ℤ) : ∀ s ∈ steps e, s.1 ≠ 0 := by
  intro s hs
  simp only [steps, List.mem_flatMap, List.mem_replicate] at hs
  obtain ⟨p, hp, -, rfl⟩ := hs
  have := (List.of_mem_zip hp).1
  simp only [D105, List.mem_cons, List.not_mem_nil, or_false] at this
  show p.1 ≠ 0
  omega

theorem rep_mono (a : ℕ) : rep (mono a) (X ^ a) := by
  refine ⟨by simp [mono], fun n hn ↦ ?_⟩
  rw [mono, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, coeff_X_pow]
  simp

/-- **Soundness of the certificate.** If `cert e c` holds, then `c` lists the coefficients
`0 … L-1` of the formal series `q⁵ η_e = etaSeries e`. -/
theorem jet_correct {e : List ℤ} {c : Jet} (h : cert e c = true) :
    ∀ n < L, c.getD n 0 = coeff n (etaSeries e) := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨he, hc⟩, hchk⟩ := h
  set C : PowerSeries ℤ := PowerSeries.mk fun n ↦ c.getD n 0 with hCdef
  have hC : rep c C := ⟨hc, fun n _ ↦ by simp [C]⟩
  have h1 := rep_applySteps false (steps e) (steps_ne_zero e) hC
  have h2 := rep_applySteps true (steps e) (steps_ne_zero e) (rep_mono (ordA e))
  rw [hchk] at h1
  have hE : partProd true (steps e) * X ^ ordA e = partProd false (steps e) * etaSeries e := by
    rw [← stepProduct_mul_partProd, Eta105Closure.stepProduct_steps he, etaSeries, mul_comm]
  have ht : trunc L (partProd false (steps e) * C) =
      trunc L (partProd false (steps e) * etaSeries e) := by
    rw [← hE, trunc_eq_trunc_iff]
    intro n hn
    rw [← h1.2 n hn, h2.2 n hn]
  obtain ⟨v, hv⟩ := (isUnit_partProd false (steps e)).exists_left_inv
  have ht2 := trunc_mul_eq_of_trunc_eq (rfl : trunc L v = trunc L v) ht
  simp only [← mul_assoc, hv, one_mul] at ht2
  intro n hn
  rw [← coeff_eq_of_trunc_eq ht2 hn]
  simp [C]

/-! ## Kernel checks of the literal data -/

theorem forms_mem : ∀ i : Fin 13, ∀ t ∈ forms.getD i [], t.2 ∈ quotients := by
  decide +kernel

theorem quot_facts : ∀ e ∈ quotients, e.length = 8 ∧ (24 : ℤ) ∣ ord24 e ∧ 0 ≤ ord24 e / 24 + 5 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Every candidate jet passes the Euler-product certificate. -/
theorem cert_all : ∀ e ∈ quotients, cert e (jetFor e) = true := by
  decide +kernel

theorem forms_cert (i : Fin 13) : ∀ t ∈ forms.getD i [], cert t.2 (jetFor t.2) = true :=
  fun t ht ↦ cert_all _ (forms_mem i t ht)

/-- The certified Laurent jets: coefficient `n` of `q⁵ η_e` for `n < 358`. -/
theorem jetFor_correct {e : List ℤ} (he : e ∈ quotients) :
    ∀ n < L, (jetFor e).getD n 0 = coeff n (etaSeries e) :=
  jet_correct (cert_all e he)

/-! ## The thirteen formal series -/

/-- Rational combination of the literal jets. -/
def formList (ts : List (ℚ × List ℤ)) : List ℚ :=
  ts.foldr (fun t acc ↦ Eta105Closure.addQ ((jetFor t.2).map fun x : ℤ ↦ t.1 * (x : ℚ)) acc) []

theorem shiftedSeries_cons (t : ℚ × List ℤ) (ts : List (ℚ × List ℤ)) :
    shiftedSeries (t :: ts) =
      PowerSeries.C t.1 * (etaSeries t.2).map (Int.castRingHom ℚ) + shiftedSeries ts := by
  simp [shiftedSeries]

theorem formList_correct : ∀ ts : List (ℚ × List ℤ), (∀ t ∈ ts, cert t.2 (jetFor t.2) = true) →
    ∀ n < L, (formList ts).getD n 0 = coeff n (shiftedSeries ts)
  | [], _, n, _ => by simp [formList, shiftedSeries]
  | t :: ts, h, n, hn => by
    rw [formList, List.foldr_cons, ← formList, Eta105Closure.getD_addQ,
      Eta105Closure.getD_map_zero _ (by simp),
      formList_correct ts (fun s hs ↦ h s (by simp [hs])) n hn,
      jet_correct (h t (by simp)) n hn, shiftedSeries_cons, map_add]
    simp [coeff_C_mul, coeff_map]

/-- `Eta105Closure`'s independently computed jets denote the same formal series. -/
theorem closure_formJ_correct : ∀ ts : List (ℚ × List ℤ), (∀ t ∈ ts, Eta105Closure.TermOK t) →
    ∀ n < L, (Eta105Closure.formJ ts).getD n 0 = coeff n (shiftedSeries ts)
  | [], _, n, _ => by simp [Eta105Closure.formJ, shiftedSeries]
  | t :: ts, h, n, hn => by
    rw [Eta105Closure.formJ_getD_cons,
      closure_formJ_correct ts (fun s hs ↦ h s (by simp [hs])) n hn,
      Eta105Closure.represents_jetOf (h t (by simp)).1.1 (h t (by simp)).2 n
        (show n < Eta105Closure.L from hn), shiftedSeries_cons, map_add]
    simp [coeff_C_mul, coeff_map, etaSeries]

def fl (i : ℕ) : List ℚ := formList (forms.getD i [])

/-- `a_n` of the `i`-th form, read from the literal jets. -/
def gc (i n : ℕ) : ℚ := (fl i).getD (n + 5) 0

theorem coeff_shifted (i : Fin 13) {n : ℕ} (hn : n < L) : coeff n (shifted i) = (fl i).getD n 0 :=
  (formList_correct _ (forms_cert i) n hn).symm

theorem coeff_G (i : Fin 13) {n : ℕ} (hn : n ≤ 352) : coeff n (G i) = gc i n := by
  rw [G, coeff_mk, coeff_shifted i (by rw [L_eq]; omega)]
  rfl

set_option maxHeartbeats 0 in
/-- Principal parts `q⁻⁵ … q⁰` cancel (checked on the certified jets). -/
theorem cancel_check : ∀ i : Fin 13, ∀ j : Fin 6, (fl i).getD j 0 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The Hecke identities on coefficients `0 … 32`, checked on the certified jets. -/
theorem hecke_check : ∀ i : Fin 13, ∀ n : Fin 33,
    gc i (11 * n) + (if 11 ∣ (n : ℕ) then 11 * gc i (n / 11) else 0) =
      ∑ j : Fin 13, Mq i j * gc j n := by
  decide +kernel

/-- The pivot matrix `(a_{j+1}(G_i))`. -/
def pivM : Matrix (Fin 13) (Fin 13) ℚ := Matrix.of fun i j ↦ gc i (j + 1)

def pivL : List (List ℚ) :=
  (List.finRange 13).map fun i ↦ (List.finRange 13).map fun j ↦ pivM i j

/-- A candidate inverse (Gauss–Jordan, unverified); checked as a *left* inverse below. -/
def pivInv : Matrix (Fin 13) (Fin 13) ℚ :=
  Matrix.of fun i j ↦ ((Eta105Closure.gaussInv pivL).getD i []).getD j 0

set_option maxHeartbeats 0 in
theorem pivInv_mul : pivInv * pivM = 1 := by
  decide +kernel

theorem trace_Mq_sq : (Mq * Mq).trace = 148 := by
  decide +kernel

/-! ## Formal statements -/

theorem coeff_shifted_lt_six (i : Fin 13) {j : ℕ} (hj : j < 6) : coeff j (shifted i) = 0 := by
  rw [coeff_shifted i (by rw [L_eq]; omega)]
  exact cancel_check i ⟨j, hj⟩

/-- Cancellation of the principal part: `q⁵ · (Σ c η_e) = q⁵ · G`. -/
theorem shifted_eq (i : Fin 13) : shifted i = X ^ 5 * G i := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [G, coeff_mk, Nat.sub_add_cancel h]
  · exact coeff_shifted_lt_six i (by omega)

theorem G_constantCoeff (i : Fin 13) : constantCoeff (G i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, G, coeff_mk]
  exact coeff_shifted_lt_six i (by norm_num)

theorem laurentEta_eq {e : List ℤ} (he : 0 ≤ ord24 e / 24 + 5) :
    laurentEta e = HahnSeries.single (-5 : ℤ) 1 *
      HahnSeries.ofPowerSeries ℤ ℚ ((etaSeries e).map (Int.castRingHom ℚ)) := by
  have ha : ((ordA e : ℕ) : ℤ) = ord24 e / 24 + 5 := by unfold ordA; omega
  rw [laurentEta, etaSeries, Paper60.etaEulerSeries, map_mul, map_pow, map_X, map_mul,
    HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, mul_one, ha,
    show (-5 : ℤ) + (ord24 e / 24 + 5) = ord24 e / 24 by ring]

theorem laurent_sum : ∀ ts : List (ℚ × List ℤ), (∀ t ∈ ts, 0 ≤ ord24 t.2 / 24 + 5) →
    (ts.map fun t ↦ HahnSeries.C t.1 * laurentEta t.2).sum =
      HahnSeries.single (-5 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ (shiftedSeries ts)
  | [], _ => by simp [shiftedSeries]
  | t :: ts, h => by
    rw [List.map_cons, List.sum_cons, laurent_sum ts (fun s hs ↦ h s (by simp [hs])),
      laurentEta_eq (h t (by simp)), shiftedSeries_cons, map_add, map_mul,
      HahnSeries.ofPowerSeries_C]
    ring

/-- **The formal Laurent series of each combination is a power series** (principal parts cancel). -/
theorem formLaurent_eq (i : Fin 13) : formLaurent i = HahnSeries.ofPowerSeries ℤ ℚ (G i) := by
  rw [formLaurent, laurent_sum _ (fun t ht ↦ (quot_facts _ (forms_mem i t ht)).2.2)]
  change _ * HahnSeries.ofPowerSeries ℤ ℚ (shifted i) = _
  rw [shifted_eq, map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc,
    HahnSeries.single_mul_single]
  simp

/-- **Formal Hecke identities** through the Sturm bound: `a_n(T₁₁ G_i) = a_n(Σ_j M_{ij} G_j)`
for `0 ≤ n ≤ 32`. -/
theorem hecke_formal (i : Fin 13) (n : ℕ) (hn : n ≤ 32) :
    coeff n (heckeT11 (G i)) = coeff n (∑ j : Fin 13, PowerSeries.C (Mq i j) * G j) := by
  have hk := hecke_check i ⟨n, by omega⟩
  simp only at hk
  rw [heckeT11, coeff_mk, map_sum]
  simp only [coeff_C_mul]
  simp only [coeff_G _ (show n ≤ 352 by omega)]
  rw [coeff_G i (show 11 * n ≤ 352 by omega)]
  split_ifs at hk ⊢ with h11
  · rw [coeff_G i (show n / 11 ≤ 352 by omega)]
    exact hk
  · exact hk

/-- **Pivot invertibility**: the matrix `(a_{j+1}(G_i))_{i,j < 13}` is invertible. -/
theorem pivot_isUnit : IsUnit (Matrix.of fun i j : Fin 13 ↦ coeff ((j : ℕ) + 1) (G i)) := by
  have h : (Matrix.of fun i j : Fin 13 ↦ coeff ((j : ℕ) + 1) (G i)) = pivM := by
    ext i j
    have := j.isLt
    simp only [Matrix.of_apply, pivM]
    exact coeff_G i (by omega)
  rw [h, Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_det_of_left_inverse pivInv_mul

/-! ## Bridge to the analytic cusp forms of `Eta105Closure` -/

theorem closure_fc_eq (i : Fin 13) {m : ℕ} (hm : m ≤ 352) :
    Eta105Closure.fc i m = coeff m (G i) := by
  rw [G, coeff_mk, Eta105Closure.fc,
    closure_formJ_correct _ (Eta105Closure.allTerm_prop i) _ (by rw [L_eq]; omega)]
  rfl

/-- The `q`-expansion of the **actual cusp form** `Eta105Closure.F i ∈ S₂(Γ₀(105))` agrees with
the formal series `G i` through `q³⁵²`. -/
theorem qExpansion_F (i : Fin 13) {m : ℕ} (hm : m ≤ 352) :
    (UpperHalfPlane.qExpansion 1 (Eta105Closure.F i : UpperHalfPlane → ℂ)).coeff m =
      ((coeff m (G i) : ℚ) : ℂ) := by
  rw [Eta105Closure.coeff_F i hm, closure_fc_eq i hm]

/-- **Endpoint.**
1. Kernel-certified Laurent jets: for each of the 18 eta quotients, the literal jet is the formal
   series `q⁵ η_e` (Euler products) through `q³⁵²`.
2. Each formal Laurent combination equals the power series `G i`, with `a₀(G i) = 0`.
3. Formal Hecke identities for `T₁₁` with the recorded matrix on coefficients `0 … 32`.
4. The pivot matrix `(a_{j+1}(G_i))` is invertible.
5. `tr(M²) = 148`.
6. Analytic bridge: `G i` is the `q`-expansion (through `q³⁵²`) of the actual cusp form
   `Eta105Closure.F i`. On their span `W`, `tr(T₁₁²|W) = 148`, reused from `Eta105Closure`. -/
theorem result :
    (∀ e ∈ quotients, ∀ n < L, (jetFor e).getD n 0 = coeff n (etaSeries e)) ∧
    (∀ i : Fin 13, formLaurent i = HahnSeries.ofPowerSeries ℤ ℚ (G i) ∧
      constantCoeff (G i) = 0) ∧
    (∀ i : Fin 13, ∀ n ≤ 32,
      coeff n (heckeT11 (G i)) = coeff n (∑ j : Fin 13, PowerSeries.C (Mq i j) * G j)) ∧
    IsUnit (Matrix.of fun i j : Fin 13 ↦ coeff ((j : ℕ) + 1) (G i)) ∧
    (Mq * Mq).trace = 148 ∧
    (∀ i : Fin 13, ∀ m ≤ 352,
      (UpperHalfPlane.qExpansion 1 (Eta105Closure.F i : UpperHalfPlane → ℂ)).coeff m =
        ((coeff m (G i) : ℚ) : ℂ)) ∧
    LinearMap.trace ℂ Eta105Closure.W
      (Trace105.T.restrict Eta105Closure.W_stable * Trace105.T.restrict Eta105Closure.W_stable) =
        148 :=
  ⟨fun _ he ↦ jetFor_correct he, fun i ↦ ⟨formLaurent_eq i, G_constantCoeff i⟩,
    fun i n hn ↦ hecke_formal i n hn, pivot_isUnit, trace_Mq_sq, fun i _ hm ↦ qExpansion_F i hm,
    Eta105Closure.trace_W⟩

end Paper60.IndependentWork.Eta105Series
