# Paper 60 · X₀(38), X₀(44), X₀(45), X₀(54), X₀(81), Table 1 rows 6 and 7 (Opus eight-hour shift)

16–17 December 2026 (22:46–01:15 and, after a usage-limit pause, 07:00–08:30) · branch `claude/paper60-x81` (from `claude/paper60-x0-42` at `6920178`) ·
Claude Code (Claude Opus 5.5; Opus 5.5 and Fable 5.2 subagents, see below) · Lean `v4.37.0-rc1`

New Lean files are in [`Paper60/OpusBases/X81/`](../Paper60/OpusBases/X81/All.lean) and
[`Paper60/OpusBases/X54/`](../Paper60/OpusBases/X54/All.lean), with umbrellas `X81/All.lean` and
`X54/All.lean`. The generators and READMEs are in [`certificates/opusbases/x81/`](../certificates/opusbases/x81/README.md)
and [`certificates/opusbases/x54/`](../certificates/opusbases/x54/README.md). No existing module,
import, audit, manifest, companion or the manuscript was changed.

## Results

| Theorem | Statement | Method |
|---|---|---|
| `X81.full81` ([Classification](../Paper60/OpusBases/X81/Classification.lean)) | `X0Batch.Full 81 4 18` | canonical cone `u·x₂ = x₁²`, cyclic cubic `y³ = t⁶ + 9t³ + 27`, `t = 3η(27τ)/η(3τ)`; the vertex is fixed, so every automorphism is a Möbius map on `t` permuting the six roots (6 maps mod 19), kernel ≤ 3 |
| `X54.full54` ([Classification](../Paper60/OpusBases/X54/Classification.lean)) | `X0Batch.Full 54 4 36` | smooth quadric `y₀y₃ = y₁y₂`, cubic `y₀³ − 8y₁³ + y₂³ + y₃³ = 0`, i.e. `t³(w³ − 8) + w³ + 1 = 0`; every automorphism preserves the ruling `w` (Möbius on the roots of `w⁶ − 7w³ − 8`, 6 maps mod 19, kernel ≤ 3) or exchanges the rulings (one coset): `≤ 2 · 3 · 6` |

| `T1R6.table1_row6_full_aut` ([Classification](../Paper60/OpusBases/T1R6/Classification.lean)) | Table 1 row 6: `X_Δ(28)`, `Δ = {±1, ±13}`, genus 4, exactly 36 automorphisms, all modular | quadric `r₂r₃ = r₀² + 3r₁²`, cubic `r₀³ − 9r₀r₁² + (1+3ω)r₂³ + (1+3ω̄)r₃³ = 0` from eta quotients and weight-one Eisenstein products (Fable 5.2 subagent); split coordinates over ℚ(√−3) and `μ³ = −(1+3ω)/14` give `t³(w³ − 28) + β(w³ − 1) = 0`; `w⁶ − 29w³ + 28` has 6 Möbius maps mod 61: `≤ 2·3·6` |
| `T1R7.table1_row7_full_aut` ([Classification](../Paper60/OpusBases/T1R7/Classification.lean)) | Table 1 row 7: `X_Δ(28)`, `Δ = ⟨−1, 19⟩`, genus 4, exactly 8 automorphisms, all modular | cone `r₀r₂ = r₁²`, cubic `r₃³ + 5r₁²r₃ = r₁(7r₂² − r₀²)`, all four coordinates eta quotients (two with character χ₋₄χ₋₇; Opus subagent); `Genus4.card_le_cone7` |

| `X45.full45` ([Classification](../Paper60/OpusBases/X45/Classification.lean)) | `X0Batch.Full 45 3 24` | plane quartic `x₀⁴ − 21x₀²x₁² + 9x₁⁴ + 7x₀²x₂² + 3x₁²x₂² + x₂⁴` (eta quotients; the newform cuspidal by the quartic; Opus subagent); every automorphism is linear and transports the homology `diag(1, 1, −1)`; ideal-membership certificates leave nine homology centres; a matrix fixing the centre `e₃` is `diag(±1, ±1, 1)`: `#Aut ≤ 9 · 4 = 36 < 48` (Fable 5.2 subagent) |

| `X38.full38` ([Classification](../Paper60/OpusBases/X38/Classification.lean)) | `X0Batch.Full 38 4 4` | non-Galois trigonal curve on a smooth quadric with rulings over ℚ(√−3); data from eta quotients, `T₃` and `U₂` (Opus subagent); split coordinates by ω-certificates, quadratic and cubic completeness from 9 and 15 independent products, the dichotomy from bidegree-(2,2) independence, `Disc.root_of_transform` for the branch points, kernel trivial because the four coefficient cubics span; `g` monic of degree 12 with Möbius count 2 mod 59699: `#Aut ≤ 2 · 2` (`X38.Bidegree.card_le`, generic; Fable 5.2 subagent) |

| `X44.full44` ([Classification](../Paper60/OpusBases/X44/Classification.lean)) | `X0Batch.Full 44 4 12` | as X₀(38) over ℚ(√−2): data from three eta quotients and the newform `η(2τ)η(22τ)E₁(χ₋₁₁)(2τ)` (Hecke translates stay in the level-11 oldspace; Opus subagent); branch duodecic `67¹¹g(u/67)` with Möbius count 6 mod 617: `#Aut ≤ 2 · 6` (`X38.Bidegree.card_le`; Fable 5.2 subagent) |

All endpoints have only `propext`, `Classical.choice` and `Quot.sound`. Rows 6 and 7 no longer need
the normality of the deck group (row 6, `TripleCovers.row6_of_normal`) or the Hecke tests at 3
(row 7).

Reusable pieces:

* `X81.conic_factor`: an invertible `3 × 3` matrix whose rows `aᵢ` satisfy `a₀a₂ = a₁²` comes from
  a Möbius map, `(a₀, a₁, a₂) = κ(p², pq, q²)`.
* `X54.no_cube_of_simple_root`, `X54.coeffs_eq_zero`, `X54.card_fixing_le`: for `t³ = R ∈ ℂ(w)`
  with `R` not a cube, `1, t, t²` are a basis over `ℂ(w)` and at most three automorphisms fix
  `ℂ(w)`. (`X81.Cubic` is the special case `R = g(w)` squarefree.)
* `X54.card_mobius_le` (the Möbius count for any set of automorphisms acting on `w` by Möbius
  maps that permute a list), `X54.card_le_two_mul` (two cosets).
* `X54.ruling`, `X54.adjoin_eq`: the preserve-or-exchange dichotomy for the rulings of a smooth
  quadric, through `(γ₂δ₀ − γ₀δ₂)(γ₁δ₀ − γ₀δ₁) = 0`. The statement is specific to the curve
  `t³(w³ − 8) + w³ + 1 = 0` only in the root analysis (`mobAct_of`); the quadric part is general.

## Method

**X₀(81).** The eta quotients `e₃ = η₃²η₉²`, `e₂ = η₃η₉²η₂₇`, `e₁ = η₉²η₂₇²`,
`e₀ = η₃⁻¹η₉⁶η₂₇⁻¹` give coordinates `u = e₃`, `x₁ = 3e₂`, `x₂ = 9e₁`, `Y = 3e₀` with
`u·x₂ = x₁²` and `Y³ = x₂³ + 9x₁³ + 27u³`. With `t = x₁/u` and `y = Y/u`, `y³ = g(t)`,
`g = t⁶ + 9t³ + 27` squarefree, so `X³ − g(t)` is irreducible over `ℂ(t)` and `1, y, y²` is a
basis. An automorphism acts on `(u, x₁, x₂, Y)` by a matrix `A` (`Row30.canonical_action_of_card_eq_genus`).
Transporting the cone and splitting in the basis `1, y, y²` forces `A₀₃ = A₁₃ = A₂₃ = 0` (the vertex
is fixed). The conic lemma then makes `σ(t) = q(t)/p(t)` Möbius, and the transported cubic gives
`α³g = κ³(q⁶ + 9p³q³ + 27p⁶)`, so the Möbius map permutes the roots of `g`.

**X₀(54).** The rulings of `y₀y₃ = y₁y₂` are defined over ℚ (determinant 2⁻⁴), and with
`t = y₁/y₀`, `w = y₂/y₀` the curve is `t³(w³ − 8) + w³ + 1 = 0`. It is cyclic trigonal over both
rulings, and `t ↦ 1/w, w ↦ 1/t` exchanges them. After the dichotomy, the preserving case is
analysed by expanding `λ₁³ = T(σw)·λ₀³` (with `T = t³ = −(w³ + 1)/(w³ − 8)`) in the basis
`1, t, t²` over `ℂ(w)`: `γ₁δ₁ = γ₀δ₀ = 0`, so `σ(t) = κt` or `κ/t`. A proportionality certificate
then makes `κ` constant, and evaluating `κ³(w³ + 1)(γ₂³ − 8γ₀³) = (γ₂³ + γ₀³)(w³ − 8)` (or the
swapped identity) at the roots shows that the Möbius map permutes them. The Möbius count of the six
roots is 6 modulo 19 and over ℂ, but 12 modulo 7 and 24 modulo 13, so the prime matters.

## What was checked

* `lake build` of every module and of both umbrellas (`#check` of the `Full` types and
  `#print axioms`). The data modules take 30–50 s, the others a few seconds.
* `lake env leanchecker -v` exits 0 on all 12 modules of `X81/` and all 12 of `X54/`.
* The generators reproduce `X81/Data.lean`, `X81/RankData.lean` (`git diff --exit-code`) and
  `X54/Data.lean`, `X54/RankData.lean` (SHA-256) byte for byte.
* No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` or `implemented_by` in `X81/` or
  `X54/`.
* Sage (not in Lean, used only to choose the route): the exact Möbius stabilizer of the six
  branch points of X₀(54) over ℚ(ζ₃) is 6; the dichotomy and proportionality cofactors.

## Replay

From `lean/` (the generators need Sage's Python; `quartic_certs.sage` needs `sage`):

```bash
export PATH="$HOME/.elan/bin:$PATH"; ulimit -s 262144; export LEAN_NUM_THREADS=3
for g in x81/forms.py x54/forms.py x38/forms.py x38/split.py x38/tensor.py x44/forms.py \
         x44/split.py x44/tensor.py x45/forms.py t1r6/forms.py t1r7/forms.py; do
  python3 -I -B certificates/opusbases/$g
done
sage certificates/opusbases/x45/quartic_certs.sage
git status --short          # the generated files are unchanged
lake build Paper60.OpusBases.Genus4.All
lake env leanchecker -v Paper60.OpusBases.<Module>   # for every module, see below
```

`lake env leanchecker -v` exits 0 on every module of `X81/` (12), `X54/` (12), `Genus4/` (8),
`T1R6/` (8), `T1R7/` (8), `X38/` (11), `X44/` (11) and `X45/` (9).

## Consumable by Codex

Import `Paper60.OpusBases.Genus4.All` (it imports every endpoint below).

* §8(a), Fourier-field transfers in `CheckX0Bases`: `to_fourier 38 4 4 ι (by decide)
  OpusBases.X38.full38`, `to_fourier 44 4 12 … OpusBases.X44.full44`, `to_fourier 45 3 24 …
  OpusBases.X45.full45`, `to_fourier 54 4 36 … OpusBases.X54.full54`, `to_fourier 81 4 18 …
  OpusBases.X81.full81`. Zero-based indices in `section8aLevels`: 11 (38), 16 (44), 17 (45),
  20 (54), 29 (81); `fullIndices` goes from 20 to 25 of 37.
* Table 1 indices 6 and 7: `OpusBases.T1R6.table1_row6_full_aut` and
  `OpusBases.T1R7.table1_row7_full_aut`, in the form of `table1_row1_full_aut` (genus from
  `Table1Genera`). Index 6 no longer needs `TripleCovers.row6_of_normal`, index 7 no longer needs
  the Hecke tests at 3.
* I have not written or replayed these companion lines, nor touched `Paper60.lean`,
  `Audit.lean` or the manifest.

## Open

* Genus four with irrational rulings: 38 (ℚ(√−3)), 44 (ℚ(√−2)), 61 (ℚ(i), no eta quotients).
  The dichotomy `X54.ruling` is general up to the root analysis, but these curves are not cyclic
  trigonal at 38 and 61 (modular groups of order 4 and 2), so the kernel and the branch analysis
  need the discriminant of the cubic instead of `t³ ∈ ℂ(w)`. The Möbius count also needs a
  branch polynomial over `O_K`.
* **Plane quartics 34, 43, 45 and genus five 57** (Fable 5.2 exploration, Sage only, certificates
  in the session scratchpad; to be copied into `certificates/` with the Lean work). Bounds
  `#Aut ≤ 4, 2, 36, 4` (needed `< 8, 4, 48, 8`), all from the canonical action and explicit
  polynomial certificates. Plane quartics: every model is even in `x₀`, so the conjugates of
  `σ = diag(−1, 1, 1)` are involutive homologies; their centres `P` and axes `ℓ` satisfy
  `P·∇F(w) = 0` on `ℓ` and `∇F(P) ∥ ℓ`, and ideal-membership certificates (43–152 terms) leave 3
  (34), 1 (43) or 9 (45) centres; then a permutation/centraliser step. 57: a linear-algebra
  argument on the net of quadrics (vertices of the rank-four members, the rank-one member of the
  residual net, a Gram-determinant cubic) gives `#Aut ≤ 4`. Data: weight-two eta quotients span
  `M₂(45)`; none at 34, 43, 57 (weight-four at 34, weight-six at 57, only level 129 for 43), so
  only 45 has an easy denominator. X₀(45) is in progress (data and algebra subagents).
* **Table 1 rows 3, 4, 5** (exploration): bounds 20 (row 3, needs a no-swap argument), 8, 12
  with kernel 1, non-cyclic; but there is no weight-two eta quotient at level 26 (exponents up to
  14), so the canonical coordinates need a denominator with a known divisor, i.e. new
  infrastructure. Row 3 data is over `ℤ[ζ₂₀]`.
* **X₀(38), X₀(44), X₀(61)** (exploration): non-Galois trigonal; bounds 4, 12, 2 with kernel 1
  (the four coefficient cubics of `F` span all binary cubics); rational branch sextics/duodecics
  after a Möbius change over `K`, counts 2 (p = 59699), 6 (p = 617), 1 (p = 3112295429). X₀(38)
  data is done; its algebra is in progress (Fable 5.2 subagent); X₀(44) data in progress; X₀(61)
  has no eta quotient.
* **The missing infrastructure.** Levels 34, 43, 57, 61 and Table 1 rows 3, 4, 5 all fail at the
  same point: no weight-two eta quotient exists, so there is no denominator with a known divisor
  for the canonical coordinates `fᵢ/f`. Identifying `f(τ)dτ` with a holomorphic one-form
  (`TauCeti.RiemannSurface.holomorphicOneForms`) and taking `D = div(f dτ)` (effective, degree
  `2g − 2`) would remove it for all of them; the algebra for 34, 43 and 57 is then the X₀(45)
  argument with the exploration's certificates.

