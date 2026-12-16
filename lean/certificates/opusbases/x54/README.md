# X₀(54): a curve on a smooth quadric, cyclic trigonal over both rulings

16 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5; the data modules were
ported from X₀(81) by an Opus 5.5 subagent)

Lean: [`Paper60/OpusBases/X54/`](../../../Paper60/OpusBases/X54/All.lean), endpoint
`Paper60.OpusBases.X54.full54 : X0Batch.Full 54 4 36`. Shift note:
[`notes/opus-shift8.md`](../../../notes/opus-shift8.md).

## Data (`forms.py`)

`python3 -I -B certificates/opusbases/x54/forms.py` (from `lean/`) writes `X54/Data.lean` and
`X54/RankData.lean`. A rerun reproduces them byte for byte (checked by SHA-256).

* Eta quotients (exponents at 1, 2, 3, 6, 9, 18, 27, 54): `e₀ = η₃⁻¹η₆³η₉³η₁₈⁻¹`,
  `e₁ = η₆²η₁₈²`, `e₂ = η₃²η₉²`, `e₃ = η₃³η₆⁻¹η₉⁻¹η₁₈³`.
* Canonical coordinates `y₀ = e₀`, `y₁ = e₁`, `y₂ = −e₂`, `y₃ = −e₃`. They satisfy the quadric
  `y₀y₃ = y₁y₂` (Sturm bound 37) and the cubic `y₀³ − 8y₁³ + y₂³ + y₃³ = 0` (Sturm bound 55). In
  terms of Sage's basis `B` of S₂(Γ₀(54)): `u = [B₀ + B₂, B₁, B₂, B₃]`, `y = [u₀, u₁, 3u₂ − u₀,
  3u₃ − u₁]`.
* Independence certificates for the four forms and nine products (all monomials except `(1,2)`).
* Denominator `y₁` (so `r₁ = 1`): order 2 at the cusps over d ∈ {2, 6, 18, 54}, order 1 at the
  others, `deg D = 6`.

## Model and bound

`t = y₁/y₀`, `w = y₂/y₀`: `t³(w³ − 8) + w³ + 1 = 0`. Both trigonal maps are cyclic:
`t³ = −(w³ + 1)/(w³ − 8)` and `(3v)³ = (8t³ − 1)/(t³ + 1)` with `v = s − 1/3` in the original
coordinate. `t ↦ 1/w, w ↦ 1/t` is an automorphism exchanging the rulings.

* Every automorphism acts projectively on `(1, t, w, tw)` and preserves the quadric. Writing
  `λᵢ = γᵢ + δᵢ t` over `ℂ(w)`, the quadric gives `(γ₂δ₀ − γ₀δ₂)(γ₁δ₀ − γ₀δ₁) = 0`
  (`linear_combination` with cofactors `−δ₀², γ₀δ₀, −γ₀²` from Sage). So the automorphism either
  maps `ℂ(t)` onto `ℂ(w)` or acts on `w` by a Möbius map. In the second case it acts on `t` by
  `t ↦ κt` or `t ↦ κ/t` and permutes the roots of `(w³ + 1)(w³ − 8) = w⁶ − 7w³ − 8`
  (`X54.ruling`). The proportionality step uses the certificate
  `D·(p₀x₁ − p₁x₀) = −p₁²h₀ + p₀p₁h₁ − p₀²h₂`.
* `w⁶ − 7w³ − 8` has roots 2, 3, 8, 12, 14, 18 modulo 19, and exactly 6 Möbius maps over 𝔽₁₉ permute
  them (`X54.stab`). Over ℂ the stabilizer also has order 6 (Sage, exact over ℚ(ζ₃)). Modulo 7 and
  13 the counts are 12 and 24, so the prime matters.
* At most three automorphisms fix `ℂ(w)` (`t³ ∈ ℂ(w)` is not a cube because
  `−(w³ + 1)(w³ − 8)²` has the simple root −1). The exchanging automorphisms form at most one coset
  of the preserving ones. So `#Aut ≤ 2 · 3 · 6 = 36`, the modular count.
