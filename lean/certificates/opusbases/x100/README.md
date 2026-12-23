# X₀(100): exactly twelve automorphisms, all modular (toric sextic del Pezzo argument)

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent, no
Fable, no further subagents).

Lean endpoints (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `Paper60.OpusBases.X100.field_bound : Nat.card (L100 ≃ₐ[ℂ] L100) ≤ 12`
* `Paper60.OpusBases.X100.full100 : Paper60.X0Batch.Full 100 7 12`
  (`After56.full_of_field_le genus100 _ modular100 field_bound _`, since `12 < 2 · 12`)

## Modules

Level-independent, reusable for X₀(80) (`Paper60/OpusBases/DP6/`, no level data imported):

| module | content |
|---|---|
| `DP6.Basic` | weights `wt` (centre, then hexagon vertices `(1,0),(1,1),(0,1),(−1,0),(−1,−1),(0,−1)`), the nine binomials `BZ`/`B` (twice their symmetric matrices), `QS`, `qf`, transports `Pres V A` (`Pres.mul`, `Pres.inv` for finite-dimensional `V`, `Pres.inZ`), torus restriction `Phi` (vanishes on `QS`), weight fields `D1`, `D2` and the Euler identities |
| `DP6.LieDefs` | `phi_lie`: `Φ_k(XᵀB + BX) = Σ KZ·X`; sparse integral certificates `certOK`, `of_cert` |
| `DP6.LieData` | generated (`dp6_lie.py`): certificates for the 42 off-diagonal entries and the diagonal relations |
| `DP6.Lie` | `diagAff_of_lie` (the Lie algebra of the binomials is `⟨1, D1, D2⟩`), `lie_conj`/`diagAff_conj` (an invertible transport of `QS` normalizes it) |
| `DP6.Monomial` | `monomial_of_diagAff` (normalizer ⇒ monomial with affine permutation), `goodSet` (`goodSet_card : 12`, the hexagon symmetries), `pres_QS` (Step 1 + spanning ⇒ `QS` transported), `span_of_vert`, `classify`, `eq_mul_diagonal` |
| `DP6.Torus` | `tv`, `torus_param` (`x₀ ≠ 0` ⇒ torus point), `boundary_eqs`, `gamma_euler` (pairing with `D1 x`, `D2 x`), `pair_smul` |

Level 100 (`Paper60/OpusBases/X100/`):

| module | content |
|---|---|
| `Data`, `RankData` | generated (`forms.py`): Euler certificates of the seven eta quotients to `q⁶¹`, product tables, the ten quadrics below the Sturm length 61, independence samples |
| `Forms` | the eta quotients as cusp forms on `Γ₀(100)` (trivial character), Sturm bound, `y_Q0 … y_Q9`, `sections_independent`, `products_independent` |
| `Sections` | W2 coordinates `rᵢ = zᵢ/z₀ ∈ L(canDiv z₀)`, `deg = 12`, independence, quadrics, `r_zero : r 0 = 1` |
| `TorusData` | generated (`curve.sage`): `H0, H1, H2` and `torus_cert : 400 s t = a H0 + b H1 + c H2` |
| `Curve` | `C`, `Q`, `step1`, `hvert`, `classify100`, torus kernel `tc`, `kernel100` |
| `Bound` | field level: `quad_complete`, `pres_of_act`, `faithful`, `card_le` (≤ 12) |
| `Classification` | `r_quadL`, `field_bound`, `full100` |

## The argument as formalized

1. **Forms.** The seven toric coordinates of the del Pezzo surface are single eta quotients
   (`explore.sage`):
   `z₀ = η₂η₁₀²η₅₀` (centre), `z₁ = η₄η₁₀²η₅₀²/η₁₀₀`, `z₂ = η₂²η₁₀²η₂₅/η₁`,
   `z₃ = η₂³η₁₀²η₂₅η₁₀₀/(η₁η₄η₅₀)`, `z₄ = η₂²η₁₀²η₁₀₀/η₄`, `z₅ = η₁η₁₀²η₅₀²/η₂₅`,
   `z₆ = η₁η₄η₁₀²η₅₀³/(η₂η₂₅η₁₀₀)`. Their exponent vectors are `z₀ + a·u + b·v` for the hexagon
   weights `(a, b)`, so the nine binomials hold. The tenth quadric is
   `C = 2z₀² − 2z₀z₁ − 2z₀z₂ + 2z₀z₃ − 2z₀z₄ − 2z₀z₅ + 2z₀z₆ + z₁z₂ − z₂z₃ − z₃z₄ + z₄z₅ − z₅z₆ − z₁z₆`
   (the 13 lattice points of twice the hexagon other than the doubled vertices). All ten are proved
   by the weight-four Sturm bound (index 180, length 61). No eta quotient has equal orders at all
   cusps, so the coordinates are the W2 ratios `zᵢ/z₀` (`r₀ = 1`).
2. **Transport.** Every automorphism acts on `r` by an invertible `A` with `Aᵀ Q A ⊆ Q`
   (`pres_of_act`, using the 18 independent non-pivot products).
3. **Step 1** (`Curve.step1`): a quadric `E = Σ cₗBₗ + γC ∈ Q` singular at a nonzero common zero `x`
   of `Q` has `γ = 0`.
   * Torus (`x₀ ≠ 0`): `x = x₀·tv(s, t)`; `(Dₖx)·(Ex) = 0` and the Euler identities give
     `γ·(Dₖx)·(Cx) = 0`; with `C(x) = 0` this would make `H0 = H1 = H2 = 0` at `(s, t)`, but
     `400 st` is in their ideal (`torus_cert`, cofactors of degree ≤ 7, coefficients ≤ 440).
   * Boundary (`x₀ = 0`): the binomials leave at most one adjacent pair of vertices, and `C` restricted
     to an edge is `±z_w z_{w+1}`, so `x` is a multiple of a vertex `e_w`. The entry of `E` at the edge
     monomial `z_{w+1} z_w` is `γ·C_{w+1,w}` with `C_{w+1,w} = ±1`.
4. **`QS` is transported** (`DP6.pres_QS`, `span_of_vert`): each binomial is singular at a vertex
   `e_v ∈ Z(Q)` (`hvert`); `Aᵀ Bₗ A` is singular at `A⁻¹e_v ∈ Z(Q)` (`Pres.inv`), so lies in `QS`.
5. **Normalizer** (`DP6.Lie`): `A⁻¹ D₁ A`, `A⁻¹ D₂ A` satisfy the Lie equations, hence are diagonal
   with affine diagonal (`LieData`: 171 equations `Φ_k(XᵀB_l + B_lX) = 0`, sparse certificates of at
   most three equations per target).
6. **Monomial** (`DP6.Monomial`): `A i j ≠ 0 ↔ i = π j`, `π` injective, `wt ∘ π` affine; the triple
   `(π 0, π 1, π 3)` lies in `goodSet` (12 elements, `decide`) and determines `π`.
7. **Torus kernel** (`Curve.tc`, `kernel100`): if two automorphisms give the same `π`, then
   `A = A'·diag(ν)` and `diag(ν)` transports `Q`; applying `Φ` at the centre and the six vertices to
   `diag(ν) C diag(ν) ∈ Q` gives `ν₀² = γ = ν₀νᵢ`, so `ν` is constant and `A = ν₀A'`.
8. **Count** (`Bound.card_le`): proportional matrices give the same automorphism (`faithful`, with
   `r₀ = 1`), so `σ ↦ (π 0, π 1, π 3)` is injective into `goodSet`: `#Aut ≤ 12`.

## Generators (deterministic; run from `lean/`)

```sh
python3 -I -B certificates/opusbases/x100/forms.py     # X100/Data.lean, X100/RankData.lean
python3 -I -B certificates/opusbases/x100/dp6_lie.py   # DP6/LieData.lean
sage certificates/opusbases/x100/curve.sage            # X100/TorusData.lean
sage certificates/opusbases/x100/explore.sage          # provenance only (reads ../explore-g7/*.sobj)
```

`forms.py` checks the exponent structure, Ligozat's cusp orders, the trivial character, the jets
against a direct product expansion, and the ten quadrics on the tables. Reruns reproduce the four
generated files byte for byte (MD5 on 2026-12-19: `Data` `4e37104e…`, `RankData` `abd17723…`,
`LieData` `c27b1be0…`, `TorusData` `efd6b319…`).

## Replay and checks

```sh
export PATH="$HOME/.elan/bin:$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH"
ulimit -s 262144; export LEAN_NUM_THREADS=4
systemd-run --user --scope -q -p MemoryMax=120G -p MemorySwapMax=0 \
  flock .lake/claude-build.lock lake build Paper60.OpusBases.X100.Classification
for m in DP6.Basic DP6.LieDefs DP6.LieData DP6.Lie DP6.Monomial DP6.Torus X100.Data X100.RankData \
    X100.Forms X100.Sections X100.TorusData X100.Curve X100.Bound X100.Classification; do
  systemd-run --user --scope -q -p MemoryMax=120G -p MemorySwapMax=0 \
    lake env leanchecker -v Paper60.OpusBases.$m
done
```

On Mordell (2026-12-19): `X100.Data` builds in 45 s, every other module in under 10 s;
`leanchecker -v` exits 0 on all fourteen modules (`Data` 43 s, the others 4–8 s). No `sorry`,
`admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `extern` in these files. Not
imported from `Paper60.lean`/`Audit.lean` (integration left to the caller).

## For X₀(80)

Reusable unchanged: all of `DP6/` (in the same toric coordinates the binomials, the Lie certificate,
the monomial lemma and `goodSet` are identical), `DP6.classify` with the general spanning hypothesis
`hspan : QS ≤ span (singQ Q)`, `DP6.eq_mul_diagonal`, and the patterns of `curve.sage` (torus
certificate) and `forms.py`. Level-specific for 80: the forms, `C` (it has the doubled-vertex
monomials, so the vertices are not on the curve), the boundary part of Step 1 (there
`Z(Q, g₁, g₂) = {0}`), `hspan` from rational cusps instead of vertices, and the torus kernel of
order 4 (`T_C = {(±1, ±1)}`), which needs a count `#Aut ≤ 12 · 4` in place of `kernel100`.
