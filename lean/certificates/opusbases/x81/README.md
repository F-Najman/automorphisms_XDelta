# X₀(81): the cyclic trigonal model

16 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5)

Lean: [`Paper60/OpusBases/X81/`](../../../Paper60/OpusBases/X81/All.lean), endpoint
`Paper60.OpusBases.X81.full81 : X0Batch.Full 81 4 18`. Shift note:
[`notes/opus-shift8.md`](../../../notes/opus-shift8.md).

## Data (`forms.py`)

`python3 -I -B certificates/opusbases/x81/forms.py` (from `lean/`) writes `X81/Data.lean` and
`X81/RankData.lean` byte for byte (checked with `git diff --exit-code`).

* Eta quotients (exponents at 1, 3, 9, 27, 81): `e₀ = η₃⁻¹η₉⁶η₂₇⁻¹`, `e₁ = η₉²η₂₇²`,
  `e₂ = η₃η₉²η₂₇`, `e₃ = η₃²η₉²`, weight-two cusp forms on Γ₀(81).
* Canonical coordinates `u = e₃`, `x₁ = 3e₂`, `x₂ = 9e₁`, `Y = 3e₀`. They satisfy the cone
  `u·x₂ = x₁²` (weight 4, Sturm bound 37) and the cubic `Y³ = x₂³ + 9x₁³ + 27u³` (weight 6,
  Sturm bound 55). The script checks both to the Sturm length.
* Independence: four sample coefficients with integral inverse for the forms, nine for the products
  in `pairs` (all ten monomials except `(1,1)`).
* Denominator `e₂` (so `r₁ = 3`): order 2 at the cusps over d ∈ {1, 3, 27, 81}, order 1 at the
  others, so `deg D = 6`.

## Model and bound

`t = x₁/u = 3η(27τ)/η(3τ)`, `y = Y/u`, `y³ = t⁶ + 9t³ + 27`. The sextic splits modulo 19 with
roots 5, 8, 12, 16, 17, 18, and exactly 6 Möbius maps over 𝔽₁₉ permute them (`X81.stab`, by
`decide +kernel`). The vertex of the cone is fixed by every automorphism (`X81.vertex`), so every
automorphism acts on `t` by a Möbius map permuting the six roots (`X81.exists_mobius`), and at most
three fix `ℂ(t)` (`X81.card_fixing_le`): `#Aut ≤ 3 · 6 = 18`.
