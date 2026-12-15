# Paper 60 remaining work after the CM comparison

15 December 2026 · [Proof and verification notes](2026-12-15-ordinary.md)

The first column is the [earlier Codex forecast](2026-12-15-costs.md). The second column records the estimate at `e245d58`, before starting the ordinary-prime and conductor proofs. The final column reflects the checked results described below. The estimates use the historical paid-agent scale. They are rough planning allowances, with no inference about actual charges, subscription quotas or mathematical completion percentages.

| Remaining work | Earlier | At e245d58 | After CM |
|---|---:|---:|---:|
| Numerical scans in Propositions 6.8 and 6.9 | $0 | $0 | $0 |
| Independent models and proofs | $100 | $100 | $100 |
| Galois action, Hecke and modularity in §§3–5 | $450 | $450 | $450 |
| CM dimensions and Hecke certificates in §§6–8 | $285 | $210 | $95 |
| Large-level assembly | $10 | $10 | $10 |
| Small-level bounds, specialization and descent | $425 | $410 | $410 |
| Geometric theorem, corollaries and audit | $80 | $80 | $80 |
| **Before Ogg comparisons** | **$1,350** | **$1,260** | **$1,145** |
| Ogg comparisons, deferred | $400 | $400 | $400 |
| **Total** | **$1,750** | **$1,660** | **$1,545** |

The first reduction of $90 allows $75 for the theta transformation, squarefree newness and reciprocity arguments, and $15 for the [level-33 classification](../certificates/row33/README.md). There are 25 remaining full Table 1 orders.

The further $115 reduction is confined to the CM row. The [CM comparison](../companions/ogg-port/CheckRibetComplete.lean) gives the primitive character correspondence, the precise conductor, the cusp-space dimension formula and the general Section 7 CM inequality outside the 58 exceptions. They use the same proof, so the estimate takes the saving once. The $95 provision covers the remaining comparison with the Jacobian and the Section 8 Hecke analysis. The estimates for the geometric criterion and for specializations still carry the greatest uncertainty. The Ogg allowance assumes reusable exports. A standalone Abramovich proof remains outside this plan.
