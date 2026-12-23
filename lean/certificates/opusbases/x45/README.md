# X₀(45): three weight-two cusp forms and the canonical plane quartic

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5, ported from the
X₀(54) data modules)

Lean: `Paper60/OpusBases/X45/{Data,RankData,Forms,Poles,Sections}.lean`, endpoint module
`Paper60.OpusBases.X45.Sections`.

## Data (`forms.py`, `check.sage`)

`python3 -I -B certificates/opusbases/x45/forms.py` (from `lean/`) writes `X45/Data.lean` and
`X45/RankData.lean`. A rerun reproduces them byte for byte (checked by SHA-256).
`sage certificates/opusbases/x45/check.sage` checks the same identities against Sage's basis of
S₂(Γ₀(45)) to q⁸⁰ and prints the cusp orders.

* Eta quotients (exponents at 1, 3, 5, 9, 15, 45): `e₀ = η₁η₃η₅η₁₅`, `e₁ = η₃η₉η₁₅η₄₅` (cusp
  forms), `e₂ = [−1,1,2,2,1,−1]`, `e₃ = [−1,2,2,−1,0,2]`, `e₄ = [2,0,−1,2,2,−1]`,
  `e₅ = [2,1,−1,−1,1,2]` (holomorphic; each has order 0 at two cusps). All have trivial character.
* Coordinates `y₀ = e₀ + 3e₁`, `y₁ = (e₂ − 5e₃ − e₄ − e₅)/3`, `y₂ = e₀ − 3e₁`; in Sage's basis
  `B`: `y₀ = B₀ − B₁ + 2B₂`, `y₁ = B₀ + B₁` (the newform 45a), `y₂ = B₀ − B₁ − 4B₂`.
* Quartic `F45 = y₀⁴ − 21y₀²y₁² + 9y₁⁴ + 7y₀²y₂² + 3y₁²y₂² + y₂⁴ = 0` (index 72, Sturm length 49
  in weight 8).
* `e₀` and `e₁` are the only cuspidal weight-two eta quotients on Γ₀(45), and `y₁` is not in their
  span. `X45.Forms` therefore proves that `y₁` is a cusp form from the quartic: for `s ∈ SL₂(ℤ)`,
  `9F₁⁴ = F₁²(21F₀² − 3F₂²) − (F₀⁴ + 7F₀²F₂² + F₂⁴)` with `Fⱼ = yⱼ|₂s`, `F₁` bounded and
  `F₀, F₂ → 0` (the argument of `T1R6.Cusp`).
* Independence certificates (pivot columns of the coefficient matrix and an integral inverse):
  the three forms (samples 1–3), the six quadratic monomials (samples 2–6, 10) and the fourteen
  quartic monomials other than `y₂⁴` (samples 4–16, 20).
* Denominator `e₀ = (y₀ + y₂)/2`, so `r₀ + r₂ = 2`. Orders of `e₀`: 3 at the cusps over 1 and 5,
  1 at the other six cusps; pole divisor `2∞₁ + 2∞₅`, degree 4 = 2g − 2.
