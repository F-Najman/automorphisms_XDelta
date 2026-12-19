# X₀(61): Brandt theta forms, W2 canonical coordinates, non-cyclic (3,3) model

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5 subagent).
Endpoint `Paper60.OpusBases.X61.full61 : X0Batch.Full 61 4 2` (module
`Paper60.OpusBases.X61.Classification`).

**Generators.** Run from `lean/` with `python3 -I -B`. They reproduce the files byte for byte
(MD5 checked).

* `forms.py` writes `X61/Data.lean`, `RankData.lean` and `TensorData.lean`.
* `split.py` writes `X61/SplitData.lean`.

**Forms.** The Brandt class number at 61 is 5. Five of the theta series of the lattices `I_a Ī_b`
are used, and their differences span S₂(Γ₀(61)). The `CountedGram` counts are certified to `q³¹`.
The coordinates are `x_j = 2 f_j`, where `f_j` is Sage's echelon basis.

**Model.** The canonical quadric is
`Q = X₁² − X₀X₂ + X₁X₂ + 2X₂² − X₀X₃ + X₁X₃ − X₂X₃ + X₃²`, together with a 13-term cubic.

**Canonical coordinates.** These come from `W2` instead of eta quotients:

* `rᵢ = W2.rho y₃ yᵢ`;
* the divisor is `W2.canDiv`, of degree 6.

**Split model.** The split is over `ℚ(i)`, using the matrix of
`explore-shift8/genus4-irrational/models_data.txt`. The branch polynomial `G` is monic of degree
12. It has 12 roots modulo `p = 3112295429`, and exactly one Möbius map permutes them. So
`X38.Bidegree.card_le` gives `#Aut ≤ 2`, which equals the modular count.
