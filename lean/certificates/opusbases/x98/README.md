# X₀(98): generators for `Paper60/OpusBases/X98`

19 December 2026 · Claude Code (Claude Opus 5.5, no subagents).

Endpoint: `Paper60.OpusBases.X98.full98 : X0Batch.Full 98 7 4` (genus seven, four automorphisms,
all modular), via `X98.field_bound : Nat.card (L98 ≃ₐ[ℂ] L98) ≤ 4` and
`After56.full_of_field_le`.

## Files

Run everything from `lean/`.

| script | writes | what it does |
|---|---|---|
| `forms.py` (Sage's Python: `python3 -I -B certificates/opusbases/x98/forms.py`) | `X98/QData.lean`, `X98/Data.lean`, `X98/RankData.lean` | eta-quotient Euler certificates, `ℤ[ω]` tables of the weight-one series and their products, the table of `f = 49a`, the square identity, the coordinate tables, the ten quadrics, rank samples |
| `alg.sage` (`sage certificates/opusbases/x98/alg.sage`) | `X98/SyzData.lean`, `X98/LieData.lean`, `X98/KernData.lean`, `X98/SwapData.lean` | syzygies and the evaluation certificate, the Lie algebra and the completeness certificates, the two linear stages of the kernel lemma, the inconsistency certificate for the transposition |
| `coords.sage` (`sage certificates/opusbases/x98/coords.sage`) | nothing | rederives the coordinate table `(YC \| YF)` hard-coded in `forms.py` from the explorer's model `explore-g7/data_98.sobj` and asserts equality |

`alg.sage` reads the quadrics from `X98/QData.lean`, so run `forms.py` first. Both generators are
deterministic; rerunning them reproduces the seven data files byte for byte.

## The forms (Phase 0)

The six cuspidal weight-two eta quotients of level 98 span a hyperplane of `S₂(Γ₀(98))` missing
`f(τ) − 2f(2τ)`, `f = 49a` (CM by `ℚ(√−7)`). The seventh form is `f` itself, from products of Tau
Ceti's weight-one Eisenstein series with characters modulo 7 (`χ(3) = ζ₆`, `X98/Eis.lean`):

`588 f = −E₁² + 8E₁E₇ − 7E₇² − 392 A₁₄A₂₅`,

`E_t = 14 E₁^{1,χ³}(tτ)` (`χ³ = (·/7)`, so `E₁/14` is the theta series of `x² + xy + 2y²` up to
`1/2`), `A₁₄ = E₁^{χ,χ⁴}`, `A₂₅ = E₁^{χ²,χ⁵}`. Each product has trivial character on `Γ₀(98)`.
Search (Sage, over `ℚ(ζ₆)`): the products of weight-one series of level dividing 49 span all of
`M₂(Γ₀(49))` (dimension 8); products of the series `E₁^{1,χʲ}(tτ)` alone do not reach `f`, nor do
the real-character products `θ(τ)², θ(τ)θ(7τ), θ(7τ)²`; the identity above is a sparsest rational
combination.

Cuspidality: `f² = f·(−14e₀ − 3e₁ + 2e₂ + e₄) + C` with `C` an integral combination of eleven
products `eᵢeⱼ` (checked below the weight-four Sturm length 57). At a cusp the right side tends
to zero (`f` bounded, the eta quotients vanish), so `f²`, hence `f`, does. (`f²` alone is not in
the span of the weight-four cusp eta quotients or of the `eᵢeⱼ`.)

## The coordinates

`y_j = Σᵢ YC_ji eᵢ + YF_j f` (integral). In these coordinates (see `coords.sage`):

* the nine quadrics of the singular sextic del Pezzo surface `S ⊃ X₀(98)` are the binomials
  `x₁² − 5x₁x₂ + 5x₂² − x₀x₃, x₁x₃ − x₂x₄, 5x₂x₃ + x₁x₄ − 5x₂x₄ + x₀x₅, x₃² + x₂x₅, x₃x₄ + x₁x₅,
  x₄² + 5x₁x₅ − 5x₂x₅ − x₀x₆, x₃x₅ + x₂x₆, x₄x₅ + x₁x₆, x₅² − x₃x₆`, and the tenth quadric
  `q_C` is reduced modulo them;
* the Lie algebra of these nine quadrics is spanned by `diag(1,0,0,−1,−1,−2,−3)`,
  `diag(0,1,1,2,2,3,4)` and three nilpotent matrices spanning `n = [L, L]`;
* `ker n = ⟨e₀⟩` (the singular point of `S`), `ker n² = F₃ = ⟨e₀, e₁, e₂⟩`,
  `ker n³ = F₅ = ⟨e₀, …, e₄⟩`.

The canonical coordinates on the curve are the `W2` ratios `rᵢ = yᵢ/y₆`.

## The bound (Lean modules)

* `Quad`: transports `Aᵀ QC_l A = Σₖ T_lk QC_k`; completeness of the ten quadrics; group laws.
* `Syz`: every linear syzygy of the ten quadrics has zero `q_C`-component (evaluations at 17
  integral points); the nine quadrics of `S` are contractions of syzygies; hence transports
  preserve `span(QC 1, …, QC 9)` (`preserves_S`).
* `Lie`: the Lie algebra `L` (completeness via 44 sparse linear certificates), its normalization
  by transports, the nilradical, the kernels of `n, n², n³`, and the flag lemmas
  `flag0, flag3, flag5`.
* `Points`: on `F₃` the quadrics cut out exactly the multiples of the four points
  `P_j = (−70 − 10ε√5 + 10δ√−2, 5 + ε√5, 2, 0, 0, 0, 0)` (`C_F3`); transports permute them
  (`image_P`).
* `Kern`: a transport fixing `e₀, e₁, e₂` is the identity (two linear stages: the rows `0..2`
  force the columns `3, 4`, the rows `0..4` force `5, 6`).
* `Swap`: a transport fixing `e₀, P₀, P₁` and swapping `P₂, P₃` (on `F₃` the projectivity `G`,
  defined over `ℚ(√5)`) does not exist: the rows `0..2` are inconsistent (certificate over
  `ℤ[√5]`, `Z5`).
* `Stab`: a transport with `A P₀ ∝ P₀` is a scalar (orbit–stabilizer: `P₁` lies on the line `e₀P₀`,
  so `A P₁ ∝ P₁`; then `A P₂ ∝ P₂` or `P₃`).
* `Count`: `σ ↦` (index of the point `A_σ P₀`) is injective, so `#Aut ≤ 4`.

Numerical cross-checks of the geometry (not used by Lean): over `ℚ(√5, √−2)` the eight
projectivities of `F₃` fixing `e₀` and permuting the `P_j` form a `D₄`; the stage-one linear system
is consistent exactly for the Klein four group `{1, (01)(23), (02)(13), (03)(12)}` and inconsistent
for the other four (explorer `count98.sage` finds exactly four automorphisms modulo 211). The
tangent directions of the `P_j` in `F₅/F₃` coincide in pairs, so they cannot replace the
`Swap` certificate.
