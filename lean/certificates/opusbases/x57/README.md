# X₀(57): Eichler-order theta forms, W2 coordinates, the net of quadrics

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent).
Endpoint `Paper60.OpusBases.X57.full57 : X0Batch.Full 57 5 4` (module
`Paper60.OpusBases.X57.Classification`), through `After56.full57_of_field_lt`.

**Generators.** Run from `lean/`. They reproduce the files byte for byte (MD5 checked).

* `python3 -I -B certificates/opusbases/x57/forms.py` writes `X57/Data.lean` and `X57/RankData.lean`.
* `python3 -I -B certificates/opusbases/x57/commutant.py` writes `X57/Centralizer.lean`.

The other modules (`Net`, `Isometry`, `Classify`, `Bound`, `Forms`, `Sections`,
`Classification`) are written by hand.

**Forms.** Every form in S₂(Γ₀(57)) = ⟨f(τ), f(3τ), 57a, 57b, 57c⟩ (f = 19a) is new at 19. So
the forms are differences of theta series of an Eichler order of level 3 in the quaternion
algebra ramified at 19 and ∞ (class number 6, Sage's `BrandtModule(19, 3)`). The lattices
`I_a Ī_b` give eight distinct theta series. Six of them are used (`CountedLevelGram 57 26`); their
five differences span S₂(Γ₀(57)) and are cusp forms by `thetaDiffL` (`IsoCert` modulo 57 from
the 3-adic and 19-adic normal forms). The counts are certified to `q²⁶` (Sturm length 27 in
weight 4, index 80). The coordinates are the Atkin–Lehner eigenforms

* `y₀, y₁, y₂` = the newforms 57a, 57b, 57c;
* `y₃, y₄ = f(τ) ± 3f(3τ)`.

All have integral coefficients (`2yⱼ` is an integral combination of the theta differences).

**Model.** The canonical curve is the base locus of

* `R₁ = 12y₀² − 40y₁y₂ + 4y₂² + 17y₃² + 7y₄²`,
* `R₂ = y₀y₁ − 4y₀y₂ + 3y₃y₄`,
* `R₃ = 4y₁² − 8y₁y₂ + 4y₂² − 3y₃² + 3y₄²`.

These are proved by the Sturm bound. The five forms and the twelve quadratic monomials other than
`y₀², y₀y₁, y₁²` are independent, so the three quadrics span the quadratic relations
(`quad_complete`). The coordinates are `rᵢ = W2.rho y₀ yᵢ` (`r₀ = 1`), with divisor `W2.canDiv` of
degree 8.

**Algebra** (`Isometry`, `Classify`, `Bound`). An automorphism acts by a matrix `A` up to a factor
(`Row30.canonical_action`), and `Aᵀ (net t) A = net (Bt)` (`net_transport`).

1. *Isometries* (`isometry_shape`): `Vᵀ Hᵢ V = Hᵢ` makes `V` commute with `H₁⁻¹H₂` and `H₁⁻¹H₃`.
   Their common centralizer is `diag(a, a, a, d, d)` (`Centralizer`), and `a² = d² = 1`.
2. *Blocks* (`commute_iota`): `ι = diag(1, 1, 1, −1, −1)` fixes each member of the net. So
   `AιA⁻¹` is an isometry with trace 1, hence equal to `ι`. Thus `A` preserves `⟨e₀, e₁, e₂⟩` and
   `⟨e₃, e₄⟩`.
3. *Node* (`node`): the first block of `H₃` is `8(x₁ − x₂)²`, of rank 1. The first block of
   `net s` has rank ≤ 1 only for `s₀ = s₁ = 0` (certificate `u₀³ ∈` the ideal of the six
   entries). So `B` fixes `H₃` up to a scalar.
4. *Second block* (`family`): it preserves `x₄² − x₃²` up to a scalar, so it is
   `[[α, β], [εβ, εα]]` with `ε = ±1` and `α² ≠ β²`. This block determines `B` (`s_eq`).
5. *Discriminant* (`beta_zero`): `det(net t) = 24·c₂(t)·c₃(t)`, the conic times the nodal cubic.
   Compare `det(net(Bt)) = (det A)² det(net t)` at `t = (0, 1, ±1)` and `(1, 0, ±1)`. This gives
   `α²β²(α² − β²)³ = 0`, and `(0, 1, 1)`, `(1, 0, −1)` exclude `α = 0`. So `β = 0`.
6. *Classification* (`classify`): `α⁻¹A` (for `ε = 1`) or `α⁻¹AJ` (for `ε = −1`,
   `J = diag(1, −1, −1, 1, −1)`) is an isometry with entry 1 at `(3, 3)`. So `A` is a multiple of
   `1`, `diag(−1, −1, −1, 1, 1)`, `J` or `diag(−1, 1, 1, 1, −1)`.
7. *Faithfulness* (`faithful`): proportional matrices give automorphisms that agree on the `rᵢ`
   (the factor is fixed by `r₀ = 1`). The `rᵢ` generate the field: twelve independent products in
   `L(2D)` would need `deg 2D ≥ 22`, but `deg 2D = 16`. Hence `#Aut ≤ 4 < 8` (`card_le`).

**Relation to the exploration** (`explore-shift8/planequartics/n57*.sage`). The exploration used
other coordinates, so its quadrics differ. Its kernel lemma used vertices of rank-four members;
here the commutant certificate of Row 33 is used instead. The block decomposition here comes from
the trace argument for `ι`. Its torus-weight argument on the Gram cubic is replaced by four
evaluations of the discriminant. The rank-one member of the residual net (the node) is used as in
the exploration.
