# After 56: genus-two and genus-three X₀(N) with elliptic points, and the obstruction at 60

16 December 2026 · branch `claude/paper60-x0-42` · Claude Code (Claude Opus 5.5)

All Lean files are in [`Paper60/OpusBases/After56/`](../../../Paper60/OpusBases/After56/), namespace
`Paper60.OpusBases.After56`. See the [shift note](../../../notes/opus-after56.md) for the results,
the open items and the replay commands.

## Weight-four and weight-six eta models (`w4model.py`, `w6octic.py`)

At levels 26, 50 (elliptic points of order two) and 39 (order three) every weight-two form vanishes
at the elliptic points, so there is no weight-two eta quotient. The earlier search for eta bases of
S₂(Γ₀(N)) at 26, 29, 31, 50 therefore had to fail. The canonical parameter is nevertheless a
quotient of eta quotients of weight four (order two) or six (order three).

* With the echelon basis `f = q + …`, `g = q² + …` of S₂(Γ₀(N)), the degree-two function `x = f/g`
  (26, 50) or `x = (f + g)/g` (39) has its divisor supported on the cusps. It is the weight-zero
  eta quotient `(η₂η₁₃/(η₁η₂₆))²`, `η₂η₂₅/(η₁η₅₀)` and `η₃η₁₃/(η₁η₃₉)` respectively, so
  `x = A/B` for cusp eta quotients `A, B` of weight four or six.
* `y = W/g³` (sextic) or `y = (q dx/dq)/h` (octic, `h = q³ + …`) is then `A·U/B²` or `A²·U/B³`
  with `U = y·B²/A` or `U = y·B³/A²` holomorphic. In all three cases `U` is a combination of
  two eta quotients (`13e₂ − e₃` at 26 and 39, `5e₂ − e₃` at 50).
* Lean checks `(AᵉUB)² = Σₖ cₖ AᵏBᵈ⁻ᵏ` (weight 24 or 48) by the Sturm bound, so `y² = F(x)` holds
  on the compact curve. At 26 and 50 `F` is the reversed packet sextic of `OpusBases.S{N}Model`,
  and `S{N}.full_of_relation` finishes. At 39 the model is new: the monic palindromic octic
  `x⁸ − 6x⁷ + 3x⁶ + 12x⁵ − 23x⁴ + 12x³ + 3x² − 6x + 1` splits modulo 43 with Möbius stabilizer
  count 2, and `Hyper.full_of_model` bounds the group by 4.

[`w4search.sage`](w4search.sage) finds the pairs and the combinations `U` (exploration; Lean checks
everything it uses). The generators reproduce the Lean files byte for byte:

```bash
python3 -B certificates/opusbases/after56/w4model.py 26
python3 -B certificates/opusbases/after56/w4model.py 50
python3 -B certificates/opusbases/after56/w6octic.py 39
```

The same method does not apply at the prime levels 29 and 31, where a degree-two function cannot
be an eta quotient (the only candidates `(η₁/η_N)^r` have degree `5r/4`).

## X₀(60): the bielliptic vertex (exploration, not in Lean)

[`x60_vertex.sage`](x60_vertex.sage) records the route tested for item A02–A06.

* The ten canonical quadrics are not a net, and X₀(60) is bielliptic: `w₁₅` has a one-dimensional
  fixed space on S₂(Γ₀(60)) (trace −5), so X₀(60)/w₁₅ = E has genus one.
* For `p ∈ ℂ⁷` let `I₂(p)` be the space of canonical quadrics singular at `p`. The locus
  `dim I₂(p) ≥ 6` is the single point `v = (2, 0, 1, 0, −1, 0, 1)` (Gröbner basis of the 5×5
  minors), with `dim I₂(v) = 9`. So `v` is intrinsic: every automorphism fixes the vertex of the
  cone over E ⊂ P⁵, `w₁₅` is central, and the canonical action is block-diagonal `diag(A', λ)`
  with kernel `{1, w₁₅}`.
* **Obstruction.** It remains to show that the image of Aut in Aut(E) preserving the twelve branch
  points `B = E ∩ {Q = 0}` has order 12 and not 24. The rank loci of the nine quadrics of E are
  positive-dimensional (four Veronese surfaces of rank-three quadrics), so they give no finite
  invariant. A Lean proof needs either the automorphisms of a genus-one curve (`x ↦ ±x + t`) or
  explicit coordinates of the twelve CM points in a number field with an incidence computation.
  Neither is available in this project.
