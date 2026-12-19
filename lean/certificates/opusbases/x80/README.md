# X₀(80): exactly forty-eight automorphisms, all modular (toric sextic del Pezzo argument)

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5 subagent, no
Fable, no further subagents).

Lean endpoints (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `Paper60.OpusBases.X80.field_bound : Nat.card (L80 ≃ₐ[ℂ] L80) ≤ 48`
* `Paper60.OpusBases.X80.full80 : Paper60.X0Batch.Full 80 7 48`
  (`After56.full_of_field_le genus80 _ modular80 field_bound _`, since `48 < 2 · 48`)

The level-independent part is `Paper60/OpusBases/DP6/` of X₀(100), used unchanged (binomials, Lie
certificate, `goodSet`, `DP6.classify` with the spanning hypothesis `hspan`, `DP6.eq_mul_diagonal`,
`torus_param`, `boundary_eqs`, `gamma_euler`). No `DP6/` or `X100/` file was modified.

## Modules (`Paper60/OpusBases/X80/`)

| module | content |
|---|---|
| `Data`, `RankData` | generated (`forms.py`): Euler certificates of the seven eta quotients to `q⁴⁹`, product tables, the ten quadrics below the Sturm length 49, independence samples |
| `Forms` | the eta quotients as cusp forms on `Γ₀(80)` (trivial character), Sturm bound (index 144, length 49), `y_Q0 … y_Q9`, `sections_independent`, `products_independent` |
| `Sections` | W2 coordinates `rᵢ = zᵢ/z₀ ∈ L(canDiv z₀)`, `deg = 12`, independence, quadrics, `r_zero : r 0 = 1` |
| `TorusData` | generated (`curve.sage`): `H0, H1, H2` and `torus_cert : 80 = a H0 + b H1 + c H2` |
| `Curve` | `C`, `Q`, `step1` (`torus_free`, `boundary_free`), `hspan`, `classify80`, torus kernel `tc`, `kernel80` |
| `Bound` | field level: `quad_complete` (pivot of `C` is `z₂²`, entry 2), `pres_of_act`, `faithful`, `card_le` (≤ 48) |
| `Classification` | `r_quadL`, `field_bound`, `full80` |

## The argument as formalized

1. **Forms.** The seven toric coordinates of the del Pezzo surface are single eta quotients
   (`explore.sage`):
   `z₀ = η₄²η₂₀²` (centre), `z₁ = η₄²η₈η₁₀η₂₀²/(η₂η₄₀)`, `z₂ = η₄⁵η₁₀²η₄₀/(η₂²η₈η₂₀)`,
   `z₃ = η₄⁵η₁₀η₄₀²/(η₂η₈²η₂₀)`, `z₄ = η₂η₄²η₂₀²η₄₀/(η₈η₁₀)`, `z₅ = η₂²η₈η₂₀⁵/(η₄η₁₀²η₄₀)`,
   `z₆ = η₂η₈²η₂₀⁵/(η₄η₁₀η₄₀²)`. Their exponent vectors are `z₀ + a·u + b·v` for the hexagon weights
   `(a, b)` of `DP6`, so the nine binomials hold. The tenth quadric is diagonal,
   `C = 2z₀² − z₁² + z₂² + z₃² − z₄² + z₅² + z₆²` (centre and doubled vertices only; on the torus
   `2 − s² + s²t² + t² − s⁻² + s⁻²t⁻² + t⁻²`, even in `s` and `t`). All ten are proved by the
   weight-four Sturm bound (index 144, length 49). The coordinates are the W2 ratios `zᵢ/z₀`.
2. **Transport.** Every automorphism acts on `r` by an invertible `A` with `Aᵀ Q A ⊆ Q`
   (`pres_of_act`, using the 18 independent non-pivot products).
3. **Step 1** (`Curve.step1`): a quadric `E = Σ cₗBₗ + γC ∈ Q` singular at a nonzero common zero `x`
   of `Q` has `γ = 0`. By `DP6.gamma_euler`, `γ·gₖ(x) = 0` with `gₖ(x) = (Dₖx)·(Cx)`; and
   `C = g₁ = g₂ = 0` has no nonzero solution on the surface:
   * torus (`x₀ ≠ 0`, `torus_free`): `x = x₀·tv(s, t)`; `H0, H1, H2` are polynomials in `s², t²`
     generating the unit ideal (`torus_cert`, `80` as a combination with cofactors of degree ≤ 3 in
     `s², t²`);
   * boundary (`x₀ = 0`, `boundary_free`): with `aᵥ = cᵥxᵥ²`, `C, g₁, g₂` are the three affine
     functions of the weights paired with `a`. For each vertex `v`, the affine function that is `1`
     at `v` and `0` at its neighbours, times `xᵥ²`, gives `xᵥ⁴` as a combination of `C, g₁, g₂` and
     the products `xᵥxⱼ` of non-adjacent vertices, which vanish by `DP6.boundary_eqs`. So `x = 0`.
4. **Spanning** (`Curve.hspan`): the rational boundary points `e₁ + e₂`, `e₁ − e₂`, `e₄ + e₅` lie on
   the curve; `B₂, B₅, B₆, B₀ − B₄, B₁ − B₇` are singular at the first, `B₀ + B₄, B₁ + B₇` at the
   second, `B₃, B₈` at the third (integer `decide` checks), and these span `QS`. (By the Ligozat
   orders printed by `explore.sage`, the boundary points of the curve are the twelve cusps, and these
   three are images of `1/1`, `1/2` and `1/5` or `1/10`; this identification is not used.)
5. **Monomial** (`DP6.classify`, unchanged): `A` normalizes `⟨1, D₁, D₂⟩`, so `A i j ≠ 0 ↔ i = π j`
   with `(π 0, π 1, π 3) ∈ goodSet` (12 elements).
6. **Torus kernel** (`Curve.tc`, `kernel80`): if `diag(ν)` transports `Q`, the functional `Φ` at the
   centre and the doubled vertices applied to `diag(ν) C diag(ν) ∈ Q` gives `νᵥ² = ν₀²`, and `Φ` at
   the vertices applied to the transported binomials `z₁z₃ − z₀z₂, …, z₄z₆ − z₀z₅` gives
   `ν₁ν₃ = ν₀ν₂`, `ν₂ν₄ = ν₀ν₃`, `ν₃ν₅ = ν₀ν₄`, `ν₄ν₆ = ν₀ν₅`. Hence
   `ν = ν₀·(1, ε₁, ε₁ε₃, ε₃, ε₁, ε₁ε₃, ε₃)` with `ε₁ = ν₁/ν₀`, `ε₃ = ν₃/ν₀`, `ε₁² = ε₃² = 1`.
7. **Count** (`Bound.card_le`): for each `σ` fix `β σ` with the same triple (`Function.invFun`);
   `A_σ = A_{β σ}·diag(ν_σ)` by `DP6.eq_mul_diagonal`. The map
   `σ ↦ (triple, ε₁ = 1, ε₃ = 1) ∈ goodSet × Bool × Bool` is injective: equal data give
   `ν_σ = u·ν_τ`, so `A_σ = u·A_τ`, so `σ = τ` (`faithful`, with `r₀ = 1`). Hence `#Aut ≤ 48`.

The bound 48 is attained (`full80`: the 48 modular automorphisms; numerically, `count_dp6.sage` in
`explore-g7` finds 4 diagonal parts for each of the 12 permutations), but only `< 96` is needed.

## Generators (deterministic; run from `lean/`)

```sh
python3 -I -B certificates/opusbases/x80/forms.py     # X80/Data.lean, X80/RankData.lean
sage certificates/opusbases/x80/curve.sage            # X80/TorusData.lean
sage certificates/opusbases/x80/explore.sage          # provenance only (reads ../explore-g7/*.sobj)
rm -f certificates/opusbases/x80/*.sage.py            # Sage's preparsed copies
```

`forms.py` checks the exponent structure, Ligozat's cusp orders, the trivial character, the jets
against a direct product expansion, and the ten quadrics on the tables. Reruns reproduce the three
generated files byte for byte (MD5 on 2026-12-19: `Data` `197e98f9…`, `RankData` `182d8872…`,
`TorusData` `a4af8bf0…`).

## Replay and checks

```sh
export PATH="$HOME/.elan/bin:$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin:$PATH"
ulimit -s 262144; export LEAN_NUM_THREADS=4
systemd-run --user --scope -q -p MemoryMax=120G -p MemorySwapMax=0 \
  flock .lake/claude-build.lock lake build Paper60.OpusBases.X80.Classification
for m in Data RankData Forms Sections TorusData Curve Bound Classification; do
  systemd-run --user --scope -q -p MemoryMax=120G -p MemorySwapMax=0 \
    lake env leanchecker -v Paper60.OpusBases.X80.$m
done
```

Not imported from `Paper60.lean`/`Audit.lean` (integration left to the caller).
