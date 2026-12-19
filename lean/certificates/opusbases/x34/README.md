# X₀(34): Eichler-order theta forms, W2 canonical coordinates, the plane quartic

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent).
Endpoint `Paper60.OpusBases.X34.full34 : X0Batch.Full 34 3 4` (module
`Paper60.OpusBases.X34.Classification`), through `After56.full34_of_field_lt`.

**Generators.** Run from `lean/`. They reproduce the files byte for byte (MD5 checked).

* `python3 -I -B certificates/opusbases/x34/forms.py` writes `X34/Data.lean` and `X34/RankData.lean`.
* `sage certificates/opusbases/x34/quartic_certs.sage` writes `X34/QuarticCert.lean` (delete the
  preparsed `quartic_certs.sage.py` that Sage leaves next to it).

**Forms.** Level 34 is not prime, but every form in S₂(Γ₀(34)) = ⟨f(τ), f(2τ), 34a⟩ (f = 17a)
is new at 17. So the forms are differences of theta series of an Eichler order of level 2 in the
quaternion algebra ramified at 17 and ∞ (class number 4, Sage's `BrandtModule(17, 2)`). The lattices
`I_a Ī_b` give five distinct theta series, and four of them are used (`CountedLevelGram 34 36`).
Their three differences span S₂(Γ₀(34)) and are cusp forms by `thetaDiffL`: each lattice is
isometric to `θ₀` modulo 34 (`IsoCert`, from Sage's 2-adic and 17-adic normal forms, as in
`scripts/brandt/isocert.sage`). No degeneracy maps and no weight-one forms are needed.

The counts are certified to `q³⁶` (Sturm length 37 in weight 8, index 54). The coordinates are the
Atkin–Lehner eigenforms

* `y₀ = f₀ + f₁ = f(τ) + 2f(2τ)`;
* `y₁ = f₀ + f₁ − 2f₂` (the newform 34a);
* `y₂ = f₀ − 3f₁ = f(τ) − 2f(2τ)`.

Here `f_j` is Sage's echelon basis. All three have integral coefficients.

**Model.** The canonical model is `F = −y₀⁴ − 6y₀²y₁² + 8y₁⁴ − 8y₀²y₂² + 6y₁²y₂² + y₂⁴`, which is
`F34` of `explore-shift8/planequartics`. The forms, the six quadratic monomials and the 14 quartic
monomials other than `y₂⁴` are independent. The canonical coordinates are `rᵢ = W2.rho y₀ yᵢ`
(`r₀ = 1`), with divisor `W2.canDiv`, as for X₀(43).

**Algebra** (`Homology`, `Quartic`; certificates in `QuarticCert`).

1. An automorphism acts by a matrix `A` with `F∘A = λF` (`preserves_of_act`).
2. Since `F` is even in each variable, every column `P` of `A` is the centre of an involutive
   homology preserving `F`, with axis spanned by the other two columns. The polar conditions of
   X₀(43) hold. With the same replacement of `ℓ` by `∇F(P)`, `centre_cert` gives
   `(p₀p₁)⁷ = (p₀p₂)⁷ = (p₁p₂)⁷ = 0`. Sage checks that the ideal of the ten degree-10 forms has
   only the components `e₀`, `e₁`, `e₂` and the irrelevant ideal. So the involutive homologies
   preserving `F` are the three sign changes, and every column of `A` has a single nonzero entry.
3. `monomial_cert` goes through the 27 patterns:
   * two columns in the same row give `det A = 0`;
   * for each of the five non-identity permutations a short certificate gives `d⁸ = 0` for the
     entry `d` of the first column (the invariants `m_ij²/(F_i F_j)` are −9/2, −64 and 9/2).

   So `A = diag(a, b, c)`. The coefficients of `x⁴`, `y⁴`, `z⁴`, `x²y²` and `x²z²` give
   `b² = c² = a² ≠ 0` (`diag_of_preserves`).
4. So every automorphism sends `r₁` to `±r₁` and `r₂` to `±r₂`. Since `r₀ = 1`, `ℂ(r₁, r₂)` is the
   whole field. Hence `#Aut ≤ 4 < 8` (`card_le`).

No `block` certificate and no Möbius count are needed.
