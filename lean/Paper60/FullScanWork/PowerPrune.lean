import Paper60.FullScanTargets
import Paper60.FullScanWork.Analytic

/-! # Stage `PowerPrune`: exponent-one bound for a fresh prime

For a fresh prime `q ≥ 11` (`q ∤ n`) and `e ≥ 1`, `G(n q^e) ≤ G(n q)` for the original real `G`.
The proof is `Analytic.G_pow_le`: by multiplicativity (`G_mul_pow`)
`G(n q^e) = cG (log n + 2 + e log q) K(n) κ(q,e) + 7 A(n) α(q,e) + 6 B(n) β(q,e)`.
Lemma 6.7 (`CMScanWork.Lemma67.result`, `θ(q,e) ≤ θ(q,1)`) handles the main term, and the two
genus error terms satisfy `α(q,e), β(q,e) ≤ 2/(q+1) = α(q,1) = β(q,1)`
(`αf_le_two_div`, `βf_le_two_div`). -/

namespace Paper60.FullScanWork.PowerPrune

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Analytic

theorem result : Goal.PowerPrune := by
  intro n q e hn hq h11 hqn he
  have h := G_pow_le hn hq h11 hqn he
  rwa [pow_one] at h

end Paper60.FullScanWork.PowerPrune
