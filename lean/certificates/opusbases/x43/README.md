# X₀(43): Brandt theta forms, W2 canonical coordinates, the plane quartic

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent).
Endpoint `Paper60.OpusBases.X43.full43 : X0Batch.Full 43 3 2` (module
`Paper60.OpusBases.X43.Classification`), through `After56.full43_of_field_lt`.

**Generators.** Run from `lean/`. They reproduce the files byte for byte (MD5 checked).

* `python3 -I -B certificates/opusbases/x43/forms.py` writes `X43/Data.lean` and `X43/RankData.lean`.
* `sage certificates/opusbases/x43/quartic_certs.sage` writes `X43/QuarticCert.lean`.

**Forms.** The Brandt class number at 43 is 4. Four of the seven distinct theta series of the
lattices `I_a Ī_b` are used, and their three differences span S₂(Γ₀(43)). The `CountedGram`
counts are certified to `q²⁹` (Sturm length 30 in weight 8, index 44). The coordinates are
`y₀ = f₀`, `y₁ = f₁ − f₂`, `y₂ = f₀ − 2f₁ − 2f₂` (the newform 43a), where `f_j` is Sage's echelon
basis. All three have integral coefficients.

**Model.** The canonical model is

`F = y₂⁴ + y₂²·q₂(y₀, y₁) + q₄(y₀, y₁)`, with `q₂ = 2y₀² + 8y₀y₁ + 16y₁²` and
`q₄ = −3y₀⁴ + 8y₀³y₁ + 16y₀²y₁² + 48y₀y₁³ + 64y₁⁴`.

This is `F43` of `explore-shift8/planequartics` with `(x₀, x₁, x₂) = (y₂, y₀, y₁)`. The forms,
the six quadratic monomials and the 14 quartic monomials other than `y₂⁴` are independent.

**Canonical coordinates.** They come from `W2`:

* `rᵢ = W2.rho y₀ yᵢ`, so `r₀ = 1`;
* the divisor is `W2.canDiv`, of degree 4.

**Algebra** (`Homology`, `Quartic`; certificates in `QuarticCert`).

1. An automorphism acts by a matrix `A` with `F∘A = λF` (`preserves_of_act`, as in X45).
2. Let `U`, `V`, `P` be the columns of `A`. The polar conditions of X45 hold:
   * (I) `P·∇F(ℓ×e) = 0` for all `e`;
   * (II) `∇F(P) × ℓ = 0`, with `ℓ = U × V` and `ℓ·P = det A ≠ 0`.

   By (II), `∇F(P)` is a multiple of `ℓ`. Since (I) is cubic in `ℓ`, it then holds with `ℓ`
   replaced by `∇F(P)`. Then `centre_cert` gives `p₀¹⁵ = p₁¹⁵ = 0`. These are ideal memberships
   in ℚ[p₀, p₁, p₂], found by linear algebra. Sage checks that the ideal of the ten degree-10
   forms has only the components `(p₀, p₁)` and the irrelevant ideal. So `P ∥ e₃`, and
   `diag(1, 1, −1)` is the only involutive homology preserving `F`. This replaces the
   per-chart certificates of the exploration (`certs/N43_*`), which were large in chart 1.
3. Then `A = diag(B, c)`, and `B` preserves `q₂` and `q₄` up to `c²` and `c⁴`. The certificate
   `block` gives `c⁶b = c⁶g = 0`, so `B = a·1` with `a² = c²` (`diag_of_preserves`). The block
   ideal has only the components `B = ±c·1` and the origin. This polynomial certificate stands in
   for the Möbius count of `final_check.sage`, which finds one Möbius map mod 173. The Möbius
   machinery is not used.
4. So every automorphism fixes `r₁` and sends `r₂` to `±r₂`. Since `r₀ = 1`, `ℂ(r₁, r₂)` is the
   whole field. Hence `#Aut ≤ 2 < 4` (`card_le`).
