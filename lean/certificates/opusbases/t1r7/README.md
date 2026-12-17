# Table 1, row 7: X_Δ(28), Δ = ⟨−1, 19⟩

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5; data by an Opus 5.5
subagent). Endpoint `Paper60.OpusBases.T1R7.table1_row7_full_aut` (8 automorphisms, all modular).

`forms.py` → `T1R7/Data.lean`, `T1R7/RankData.lean`. All four canonical coordinates are eta
quotients (exponents at 1, 2, 4, 7, 14, 28): `Y = η₁⁻³η₂⁹η₄⁻³η₇η₁₄⁻¹η₂₈`, `X = η₁η₂⁻¹η₄η₇⁻³η₁₄⁹η₂₈⁻³`
(character χ₋₄χ₋₇, trivial on Δ), `W = η₁⁻¹η₂⁴η₄⁻¹η₇⁻¹η₁₄⁴η₂₈⁻¹`, `Z = f₁₄ − 2f₁₄(2τ)`. The cone
`W² = XY` and the cubic `Z³ + 5W²Z = W(7X² − Y²)` hold by the Sturm bound 49. The cover is ramified
over the cusps with gcd(28, c) ∈ {2, 14}, where the width doubles; the denominator `W` gives
`D = 3(P₂ + P₁₄)`. The bound 8 is `Genus4.card_le_cone7` (no reduction modulo a prime).
