# X₀(69) forms through q³⁰⁰ and the automorphism bound

20 December 2026 · worktree `~/automorphisms_XDelta_hecke127` (branch `claude/paper60-integrate-w2`) ·
Lean v4.37.0-rc1 · Claude Code (Claude Opus 5.5 worker, no subagents).

[Check69](../../../companions/ogg-port/Check69.lean) proves
`Paper60.OpusBases.X69.full69 : X0Batch.Full 69 7 4` and closes Table 1, index 32.
The [proof and replay notes](../../../notes/2026-12-20-x69.md) describe the two good
reductions and the degree-four quotient. The final section below records the earlier
exploration of the elliptic quotient.

## Lean modules (`lean/Paper60/OpusBases/X69/`)

| module | kind | content |
|---|---|---|
| `EtaData` | generated | `W₁ = η(τ)η(23τ)`, `W₃ = η(3τ)η(69τ)`: Euler certificates through `q³⁰⁰`; `allRange`, `of_allRange` |
| `ProdData` | generated | `chiZ = (·/23)`, `divZ`, `eZ`; packed tables `jW1 jW3 jE1 jE3 jP0 … jP5`; `conv` and the Cauchy-product checks |
| `ThetaData` | generated | `th0 th1 : CountedLevelGram 69 300` (Eichler order of level 3 in the quaternion algebra ramified at 23, ∞), `iso1 : IsoCert th0.G th1.G 69`, `jD` |
| `Data` | generated | `jb` (base table), `YC`, `YD`, `jy`, `y_check` |
| `RankData` | generated | sample inverses for `jb` and `jy` |
| `Eis` | by hand | `χ : DirichletCharacter ℂ 23`, `B₁,χ = −3`, `E t = 2E₁^{1,χ}(tτ)` (`t = 1, 3`), `coeff_E`, `slash_E`, `sgn` |
| `Forms` | by hand | `W i`, `prodCusp`, `Dθ`, **`base`**, **`tab_base`**, **`coeff_base`**, `base_independent`, `y`, `tab_y`, `y_independent` |

All tables are packed jets (`decode w v`, constant-time access in the kernel). Every table check is a
`Bool` conjunction `allRange L f g = true` proved by `decide +kernel` and converted by `of_allRange`
(the `∀ n : Fin 301` form with `Array` tables used more than 95 GB and was abandoned).

## The forms

`S₂(Γ₀(69))` (dimension 7) = 23-oldforms (4) ⊕ 69a ⊕ 69b (2).

* Weight one, nebentypus `χ = (−23/·)` on Γ₀(69): the cusp forms `W₁, W₃` (the only holomorphic
  weight-one eta quotients of level 69, `eta_weight_one.sage`) and `E₁, E₃` with
  `E_t = 3 + 2 Σ_{m≥1} (Σ_{d|m} χ(d)) q^{tm}`.
* `base = (W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁, θ₁ − θ₀)`. The six products span the `w₂₃ = −1` part
  (`3W₃E₃ = −2W₁² + 6W₃² + W₁E₁ − W₁E₃ + W₃E₁`); all ten products of `W₁, W₃, E₁, E₃` together with
  the χ₋₃ Eisenstein products reach only 9 of the 10 dimensions of `M₂(Γ₀(69))` and miss 69a
  (`products_span.sage`). 69a comes from the Brandt module `(23, 3)` (8 classes, 19 distinct theta
  series): `θ₀ = θ(x² + xy + 6y²) ⊥ θ(3(2z² − zw + 3w²))`, `θ₁` the lattice with Gram matrix
  `[2,0,−1,1; 0,4,−1,2; −1,−1,18,−1; 1,2,−1,36]`; `θ₁ − θ₀ = 69a + (products)` (boxes 35·15·15·11 and
  35·25·11·9 at T = 300).
* Coordinates `y = YD⁻¹ · YC · base`: `y₀ = 69a`, `y_j = q^j + O(q⁷)` (j = 1…6), the echelon basis of the
  minus space; `y₆ = W₃²`.

## Generator and reproduction

From `lean/`:

```sh
python3 -I -B certificates/opusbases/x69/forms.py      # Sage's python3; ~1 s
md5sum Paper60/OpusBases/X69/{EtaData,ProdData,ThetaData,Data,RankData}.lean
```

Regenerated from scratch on 2026-12-20, byte-identical:

```
8c9d0acde180377fe1d8cc9885e186f7  Paper60/OpusBases/X69/EtaData.lean
b01ea203c5607b05638f01f090fdd805  Paper60/OpusBases/X69/ProdData.lean
cbdef860e077705effaaf711a3d82f39  Paper60/OpusBases/X69/ThetaData.lean
a2e5976f20ce9bacd7bb9f976f3f6a94  Paper60/OpusBases/X69/Data.lean
08fd19b17cacf7b4b9c62c4f61651e34  Paper60/OpusBases/X69/RankData.lean
292ba7b7ad1c4c4a98a45cb2a004c505  certificates/opusbases/x69/forms.py
```

Build (capped, `LEAN_NUM_THREADS=4`, `MemoryMax=100G`): EtaData 9 s, ProdData 96 s (7.9 GB),
ThetaData 118 s (15.5 GB), Data 6 s, RankData 2 s, Eis 3 s, Forms 5 s.

## Earlier exploration of the elliptic quotient

Exploration scripts here (not read by Lean): `canonical_model.sage` (the ten quadrics),
`branch1.m` (E ≅ 69a, B = two orbits of six), `branch2.m` (the hyperplanes ℓ₁, ℓ₂),
`branch3.m` (`q ≡ ℓ₁ℓ₂`, the matroid), `al_matrix.sage` (Atkin–Lehner multiplicities).
Two further Magma runs (an explicit J over the splitting field, and `AtkinLehnerOperator`) sat at
0 % CPU for over 10 minutes while four other Magma jobs were running, and were killed by PID; the
cause was not investigated.

**Model.** In the coordinates `x₀ = y₀ = 69a`, `x₁ … x₆ = y₁ … y₆` the ten quadrics are nine quadrics
`Q_S` in `x₁ … x₆` (the elliptic normal sextic `E ⊂ ℙ⁵`, `E ≅ 69a`, j = −15625/207) and
`x₀² − q(x₁ … x₆)`, with

```
q ≡ ℓ₁ℓ₂ (mod Q_S),  ℓ₁ = x₁ + 3x₂ + 5x₃ + x₄ − 8x₅ − 13x₆,  ℓ₂ = x₁ − x₂ + x₃ + x₄ − x₆.
```

So C lies on the cone over E with vertex e₀, and C → E is the projection (the bielliptic involution
`σ = w₂₃` is `diag(1, −1, …, −1)`). The branch locus `B = E ∩ {q = 0}` is two Galois orbits of six
points, `B₁ = E ∩ {ℓ₁ = 0}` and `B₂ = E ∩ {ℓ₂ = 0}` (presumably the fixed points of w₂₃ with CM by
discriminants −23 and −92; not checked), each defined over a sextic field (Magma's splitting field
has absolute degree 6; presumably the Hilbert class field of ℚ(√−23)).

**Matroid** (`branch3.m`). The twelve points form six pairs; the linearly dependent 6-subsets of B are
exactly the 20 unions of three pairs (no 5-subset is dependent). The pairing should be the involution
ι of E induced by w₃ (= w₆₉ on E): on the w₂₃ = −1 coordinates `y₁ … y₆`, w₃ is a rational
involution J with eigenvalue +1 of multiplicity 4 and −1 of multiplicity 2 (`al_matrix.sage`). That
J realizes the pairing on B was not checked (UNVERIFIED).

**Proposed proof of `#Aut ≤ 4`.**

1. *Vertex and hyperplane* (adapt `X60.QuadC`): the nine `Q_S` are transported to quadrics singular
   at `A⁻¹e₀`; pairwise proportionality of `Q_k A⁻¹e₀` and a 2 × 2-minor certificate give `A e₀ ∝ e₀`;
   `Q₀ e₀ = e₀` gives `Aᵀe₀ ∝ e₀`. So `A = (a) ⊕ A'` and σ is central; `dichotomy` gives fibres of
   size ≤ 2.
2. *Completeness of B* (as `X60.Points`): explicit points `P₁ … P₁₂ ∈ K⁶`, K = ℤ[α][ω] (α³ = α + 1,
   ω² = ω − 6), with an `evalC` that is injective (irreducibility of x³ − x − 1 over ℚ(√−23)) and an
   `evalP` to some 𝔽_p where H splits. Split `ℓ₁ℓ₂ ≡ q` (rational), then the rank-two identities
   `m_S m_{S^c} ≡ λ_S q (mod Q_S)` (S a union of three pairs, coefficients in K), leaves on the
   3-spaces `⟨p_{a,+}⟩ ⊕ V₋`.
3. *Pairing is canonical*: 20 dependence identities over K and 904 independence certificates
   (inverses mod p). A realized permutation preserves the dependent sets, hence the pairing; then
   `A' J A'⁻¹` realizes the same permutation as J, so `A'J = JA'` (frame uniqueness; trace(J) ≠ 0).
4. *Möbius part*: A' preserves `V₊ = ker(J − 1)` (dim 4) and `V₋` (dim 2) and permutes the six points
   `(1 + J)P_a ∈ V₊`; a cross-ratio test modulo p over the 720 permutations of six points in ℙ³
   (Gale dual: six points of ℙ¹ = E/ι) should leave only the identity (not computed: UNVERIFIED;
   numerically #Aut = 4, so `Aut(E, B) = ⟨ι⟩`); then `A' ∈ {λ, λJ}`.
5. Count: `#Aut ≤ 2 · 2 = 4 < 8`, then `After56.full_of_field_le X0Batch.Cover69.base_genus …
   OpusFour.TgapBases.modular69 field_bound`.

Estimate: ≈ 1.0–1.5M tokens (K arithmetic for a sextic field, completeness tree, 924 determinant
certificates, the commutation and six-point steps, plus the transport/count assembly). The
5-subset/6-subset numerics and the count `#Aut = 4` over 𝔽₁₆₅₇ (`explore-t1/auto_b69_k1.log`) are
Magma computations, not proofs.
