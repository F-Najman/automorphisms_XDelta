# X₀(60): eta-quotient canonical coordinates, poles and the ten quadrics

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5 subagent; ported from
the X₀(54) template)

Lean: [`Paper60/OpusBases/X60/`](../../../Paper60/OpusBases/X60/Sections.lean) (`Data`, `RankData`,
`Forms`, `Poles`, `Sections`).

## Data (`forms.py`)

`python3 -I -B certificates/opusbases/x60/forms.py` (from `lean/`) writes `X60/Data.lean` and
`X60/RankData.lean`. A rerun gives the same files byte for byte (checked by SHA-256).

* Eta quotients (exponents at 1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60): `e₀ = η₄η₁₂η₂₀η₆₀`,
  `e₁ = η₆η₁₀η₁₂η₂₀`, `e₂ = η₆²η₃₀²`, `e₃ = η₃η₄η₅η₆₀`, `e₄ = η₃η₅η₆η₁₀`, `e₅ = η₂η₆η₁₀η₃₀`,
  `e₆ = η₁η₃η₅η₁₅`. All are cusp forms on Γ₀(60) with trivial character. Their Euler
  certificates go through `q^49`.
* Echelon basis `y_k = q^(k+1) + O(q⁸)` (Sage's `CuspForms(Gamma0(60), 2).basis()`; the
  generator asserts the first 14 coefficients):
  `y₀ = 2e₀ − e₁ + 2e₂ − 2e₃ + e₄ + e₅`, `y₁ = e₁`, `y₂ = e₂`, `y₃ = e₀`,
  `y₄ = e₁ − e₂ + 2e₃ − e₄ + e₆`, `y₅ = −e₀ + e₁ − e₅`, `y₆ = e₀ − e₁ + e₂ − e₃ + e₅`.
  So `e₅ = y₁ − y₃ − y₅`.
* Tables of the 28 products `y_a y_b` and kernel checks of the ten quadrics `Q₀, …, Q₉` below the
  weight-four Sturm length 49 (index 144). The pivots `x₀x₂, x₀x₃, x₀x₄, x₀x₅, x₀x₆, x₁x₃, x₁x₄,
  x₁x₅, x₂x₄, x₂x₅` each occur in exactly one quadric, with coefficient 1.
* Independence certificates for the seven forms (samples 1–7, identity inverse) and for the 18
  non-pivot products in `pairs` (samples 2–14, 16–19, 22, scale 5).
* Denominator `e₅`: by Ligozat it has order exactly 2 at each of the 12 cusps, so the pole divisor
  is the sum of all cusps, of degree `12 = 2g − 2` (g = 7). X₀(60) has no elliptic points. The
  generator asserts the same value for the Lean-side check `(60 / gcd(60, a²)) ·
  etaQuotientOrder 60 e₅ (gcd(60, a)) = 2` for all `a < 60`.

## Lean endpoints (`X60/Sections.lean`)

`r i = yᵢ / e₅` on the compact curve `Y` of `gammaDelta 60 ⊤`: `r_mem`, `poles_degree` (= 12),
`poles_nonneg`, `r_independent`, `products_r_independent` (over `pairs : Fin 18 → Fin 7 × Fin 7`,
defined in `RankData`), `r_Q0`, …, `r_Q9`, `r_norm : r 1 - r 3 - r 5 = 1`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

## Replay

From `lean/`, one module at a time:

```sh
export PATH="$HOME/.elan/bin:$PATH"; ulimit -s 262144; export LEAN_NUM_THREADS=3
python3 -I -B certificates/opusbases/x60/forms.py
for m in Data RankData Forms Poles Sections; do
  systemd-run --user --scope -q -p MemoryMax=60G -p MemorySwapMax=0 \
    flock .lake/claude-build.lock lake build Paper60.OpusBases.X60.$m
done
lake env leanchecker -v Paper60.OpusBases.X60.Sections
```

Build times on Mordell (2026-12-17): Data 42 s, RankData 3 s, Forms 4–6 s, Poles 3 s,
Sections 3 s. `leanchecker` takes 4 s on Sections and 39 s on Data.
