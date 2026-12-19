# X₀(60): eta-quotient canonical coordinates, poles and the ten quadrics

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5 subagent; ported from
the X₀(54) template)

Lean: [`Paper60/OpusBases/X60/`](../../../Paper60/OpusBases/X60/Sections.lean) (`Data`, `RankData`,
`Forms`, `Poles`, `Sections`).

## Data (`forms.py`)

`python3 -I -B certificates/opusbases/x60/forms.py` (from `lean/`) writes `X60/Data.lean` and
`X60/RankData.lean`. A rerun gives the same files byte for byte (checked by SHA-256).

* Eta quotients (exponents at 1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60): `e₀ = η₄η₁₂η₂₀η₆₀`,
  `e₁ = η₆η₁₀η₁₂η₂₀`, `e₂ = η₆²η₃₀²`, `e₃ = η₃η₄η₅η₆₀`, `e₄ = η₃η₅η₆η₁₀`, `e₅ = η₂η₆η₁₀η₃₀`,
  `e₆ = η₁η₃η₅η₁₅`. All are cusp forms on Γ₀(60) with trivial character. Their Euler
  certificates go through `q^49`.
* Echelon basis `y_k = q^(k+1) + O(q⁸)` (Sage's `CuspForms(Gamma0(60), 2).basis()`; the
  generator asserts the first 14 coefficients):
  `y₀ = 2e₀ − e₁ + 2e₂ − 2e₃ + e₄ + e₅`, `y₁ = e₁`, `y₂ = e₂`, `y₃ = e₀`,
  `y₄ = e₁ − e₂ + 2e₃ − e₄ + e₆`, `y₅ = −e₀ + e₁ − e₅`, `y₆ = e₀ − e₁ + e₂ − e₃ + e₅`.
  So `e₅ = y₁ − y₃ − y₅`.
* Tables of the 28 products `y_a y_b` and kernel checks of the ten quadrics `Q₀, …, Q₉` below the
  weight-four Sturm length 49 (index 144). The pivots `x₀x₂, x₀x₃, x₀x₄, x₀x₅, x₀x₆, x₁x₃, x₁x₄,
  x₁x₅, x₂x₄, x₂x₅` each occur in exactly one quadric, with coefficient 1.
* Independence certificates for the seven forms (samples 1–7, identity inverse) and for the 18
  non-pivot products in `pairs` (samples 2–14, 16–19, 22, scale 5).
* Denominator `e₅`: by Ligozat it has order exactly 2 at each of the 12 cusps, so the pole divisor
  is the sum of all cusps, of degree `12 = 2g − 2` (g = 7). X₀(60) has no elliptic points. The
  generator asserts the same value for the Lean-side check `(60 / gcd(60, a²)) ·
  etaQuotientOrder 60 e₅ (gcd(60, a)) = 2` for all `a < 60`.

## Lean endpoints (`X60/Sections.lean`)

`r i = yᵢ / e₅` on the compact curve `Y` of `gammaDelta 60 ⊤`: `r_mem`, `poles_degree` (= 12),
`poles_nonneg`, `r_independent`, `products_r_independent` (over `pairs : Fin 18 → Fin 7 × Fin 7`,
defined in `RankData`), `r_Q0`, …, `r_Q9`, `r_norm : r 1 - r 3 - r 5 = 1`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

## Replay

From `lean/`, one module at a time:

```sh
export PATH="$HOME/.elan/bin:$PATH"; ulimit -s 262144; export LEAN_NUM_THREADS=3
python3 -I -B certificates/opusbases/x60/forms.py
for m in Data RankData Forms Poles Sections; do
  systemd-run --user --scope -q -p MemoryMax=60G -p MemorySwapMax=0 \
    flock .lake/claude-build.lock lake build Paper60.OpusBases.X60.$m
done
lake env leanchecker -v Paper60.OpusBases.X60.Sections
```

Build times on Mordell (2026-12-17): Data 42 s, RankData 3 s, Forms 4–6 s, Poles 3 s,
Sections 3 s. `leanchecker` takes 4 s on Sections and 39 s on Data.

# The automorphism bound `#Aut X₀(60) ≤ 24` and `full60`

17 December 2026 · Claude Code (Claude Opus 5.5) · Lean modules `KRing`, `Alg`, `Points`, `Realize`,
`HyperData`, `StabData`, `Hyper`, `Stab`, `QuadC`, `Count`, `Classification`, `Row29`, `All`.

## Argument

Coordinates `x₀, …, x₆` are the echelon basis above; `QC k` (`QuadC.QZ`) is twice the symmetric matrix
of `Q_k`. Every automorphism acts on the canonical coordinates by an invertible `A`
(`Row30.canonical_action_of_card_eq_genus`).

1. **Transport** (`Count.transport_of_act`, `quad_complete`): `Aᵀ QC_l A` lies in the span of the ten
   quadrics, because the 18 non-pivot products are independent.
2. **Vertex** (`QuadC.vertex`): the nine quadrics with `QC_k v = 0`, `v = (2, 0, 1, 0, −1, 0, 1)`, are
   transported to quadrics singular at `A⁻¹v`. So `QC_0 A⁻¹v`, `QC_1 A⁻¹v`, `QC_2 A⁻¹v` are pairwise
   proportional, and fifteen of their 2 × 2 minors give the squares of the six linear forms that
   cut out `ℂ v` (`vertex.sage`). Hence `A v ∝ v` and `A` preserves `h = x₀ + x₂ − x₄ + 2x₆`
   (`hyper_inv`, since `QC_0 v = h`).
3. **Branch points** (`points.sage`, `Points.elim`): every common zero of the quadrics and `h` in
   `ℂ⁷` is a multiple of one of twelve points `β i` with coordinates in `K = ℤ[√5][√−3]`
   (`KRing`; exact arithmetic by `decide`, embedding `evalC` injective by irrationality of `√5`). The
   proof splits along 8 rank-two quadrics `ℓℓ' ∈ span(Q) + h·ℂ⁷` into 32 leaves. So `A` permutes
   the twelve points through a linear map `g` of the hyperplane (`Count.realize_of`), and the
   permutation lies in the group `R` of permutations realized by linear maps (`Realize`).
4. **`|R| ≤ 12`** (`hyper.sage`, `Hyper`, `Stab`). Reduce modulo `𝔭 = (1009, √5 − 244, √−3 − 260)`
   (`evalP`). Of the 462 six-sets through point `0`, 34 are dependent (relations over `K`) and 428
   independent (inverse matrices modulo `𝔭`). Completeness is checked through base-12 keys of
   increasing tuples. A realized `π` fixing `0` permutes the dependent ones, so it preserves the
   number of them through each point (`edgeCount_perm`). Hence it fixes `11` and preserves the cells
   `{2,4,7,9}`, `{1,3,8}`, `{5,6,10}`. On the frame `W = (0,11,2,4,7,9)`, `fP = 1` this leaves 72
   candidates. The identity forces `g` scalar (`scalar_of_fix`, `frame`). Each of the other 71 violates
   the cross-ratio identity `cross_P` (determinant multiplicativity over `ℂ`, transferred through `K`
   to `𝔽_𝔭`) at a test point (`StabData.tests_check`). So the stabilizer of `0` in `R` is trivial
   (`stab_trivial`) and `|R| ≤ 12` (`card_R_le`).
5. **Kernel** (`QuadC.dichotomy`): two automorphisms with the same permutation have matrices that
   agree on the hyperplane up to a scalar. Then they are proportional or differ by the reflection in
   the hyperplane (evaluate `Q_0` at `e₀`; no quadric contains `x₀²`). With `faithful` (the 18
   products generate the function field and `r₁ − r₃ − r₅ = 1`), every fibre of `Aut → R` has at most
   two elements: `Count.card_le : #Aut ≤ 2 · 12 = 24`.
6. `Classification.full60 : X0Batch.Full 60 7 24` via `After56.full60_of_field_lt`, and
   `Row29.table1_row29` (Table 1 row 29, genus 15, order 16, all modular) from
   `After56.table1_row29_of_full60`. Its only hypothesis is centrality of `⟨13⟩`, which the FLT
   companion proves (`Paper60.table1_row29_central`).

## Generators

From `lean/`, each deterministic (rerun checked by SHA-256):

```sh
sage certificates/opusbases/x60/points.sage   # Paper60/OpusBases/X60/Points.lean
sage certificates/opusbases/x60/hyper.sage    # X60/HyperData.lean and X60/StabData.lean
sage certificates/opusbases/x60/vertex.sage   # prints the minor certificate inlined in X60/QuadC.lean
```

`branch_common.sage` (loaded by all three) recomputes the twelve points by primary decomposition
over ℚ and sorts them, which fixes their indices.

## Replay

```sh
export PATH="$HOME/.elan/bin:$PATH"; ulimit -s 262144; export LEAN_NUM_THREADS=3
systemd-run --user --scope -q -p MemoryMax=80G -p MemorySwapMax=0 \
  flock .lake/claude-build.lock lake build Paper60.OpusBases.X60.All
for m in KRing Alg Points Realize HyperData StabData Hyper Stab QuadC Count Data RankData Forms \
    Poles Sections Classification Row29 All; do
  lake env leanchecker -v Paper60.OpusBases.X60.$m
done
```

Times on Mordell: `HyperData` 46 s build and 54 s `leanchecker`, `Points` 33 s `leanchecker`, the
rest under 10 s each. Kernel `decide` on list-quantified certificates (`∀ e ∈ l, …`) used more than
80 GB, while the `Bool` form `l.all (fun e => decide …) = true` takes seconds. The generators
therefore use the `Bool` form throughout.
