# Table 1, row 9: `X_Δ(31)`, `Δ = ⟨26⟩`, has exactly 10 automorphisms

Endpoint: `Paper60.OpusBases.T1R9.table1_row9_full_aut` in `Paper60/OpusBases/T1R9/Classification.lean`
(also `field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 10`). Both depend only on `propext`,
`Classical.choice`, `Quot.sound`. Proved by Claude Opus 5.5, 2026-12-19.

## The argument

`X_Δ(31)` has genus 6 and is canonical. Six quadrics cut it out (`GeoData.QZ`). Five of them
span the ideal of a smooth quintic del Pezzo surface `S`; the sixth, `q_C`, is the residual
quadric.

1. **Canonical action** (`Quad`). An automorphism acts on the canonical coordinates `r` by an
   invertible matrix `A` up to a factor (`Row30.canonical_action_of_card_eq_genus`), and `A`
   transports the six quadrics.
2. **Syzygies** (`Geo`, `Syz`). The five quadrics of `S` are the `4 × 4` Pfaffians of a skew
   `5 × 5` matrix `Ω(x)` of linear forms, so the rows of `Ω` are linear syzygies. An evaluation
   certificate at 56 points shows these are all the linear syzygies, and that `q_C` occurs in
   none of them. Transporting the rows gives `T_{l0} = 0` for `l ≥ 1`, so `A` preserves the
   quadrics of `S`. It also gives `2 Ω(Ax) T_S = G Ω(x)`.
3. **Congruence** (`Skew`). The skew structure is unique: a commutant certificate gives
   `H AZ_i = AZ_i Hᵀ ⇒ H` scalar. Hence `Ω(Ax) = c P Ω(x) Pᵀ` with `c ≠ 0` and `P` invertible.
4. **Five decomposable forms** (`Rank2`, `Lines`). Let `N` be the annihilator of `{Ω(x)}`, a
   4-dimensional space of skew forms (`NZ`). The congruence `ω ↦ Pᵀ ω P` preserves `N` and
   decomposability.
   * The decomposable forms in `N`, i.e. the common zeros of the five `4 × 4` Pfaffians in `P³`,
     are exactly five points `ω_k`. The proof is an elimination certificate (`Rank2Cert`)
     together with a root count of the quintic `5X⁵ + 21X⁴ + 8X³ − 59X² − 75X − 25`.
   * The five points are defined over the quintic subfield `ℚ(e)` of `ℚ(ζ₃₁)`, where
     `e⁵ + e⁴ − 12e³ − 21e² + e + 5 = 0`. Arithmetic in `ℤ[e]` is in `K5`; complex values are
     taken at a root `η`.
   * So the automorphism induces a permutation `π ∈ S₅` of the `ω_k`.
5. **Lines and points** (`Lines`).
   * `ker ω_i ∩ ker ω_j` is spanned by `y_ij`, the vertex of the line `ℓ_ij` of `S`.
   * The fifteen points `s_ijm = ℓ_ij ∩ ℓ_kl` satisfy `Ω(s_ijm) = y_ij ∧ y_kl`.
   * `A` maps `s_{πi πj πm}` to a nonzero multiple of `s_ijm`.
6. **Invariant** (`Inv`). Normalize the three points of `ℓ_ij` so that they sum to 0, and let
   `v` be the values of `q_C` at them.
   * Then `P₂/E₁² = Σv²/(Σv)²` equals `19/49` on the five edges `{k, k+1}` of a pentagon and
     `19/25` on the five diagonals.
   * `q_C(Ax) = T₀₀ q_C(x)` on `S`, and `A` maps the normalized points of `ℓ_{πiπj}` to a common
     multiple of those of `ℓ_ij`. Hence `π` preserves the edges.
7. **Count** (`Count`).
   * If `π_σ` and `π_τ` agree on the edge `{0, 1}`, they agree everywhere (`pent_rigid`).
   * Then `P_σ P_τ⁻¹` fixes every line `y_ij`. Since five of the `y_ij` form a basis and a sixth
     has all coordinates nonzero (`frame`), `P_σ P_τ⁻¹` is a scalar. So `A_σ ∝ A_τ` and `σ = τ`.
   * There are ten ordered edges, so `#Aut ≤ 10`, the number of modular automorphisms.

**Forms** (`Theta`, `Char`, `Forms`, `Coords`, `Sections`).
* `g = θ₁ − θ₂`, where `θ₁`, `θ₂` are the theta series of `x² + xy + 8y²` and `2x² + xy + 4y²`. These
  are binary lattices of determinant 31, handled with Tau Ceti's Hecke–Schoeneberg theorem on
  `Γ₁(31)`, with nebentypus the Legendre symbol `(·/31)`.
* `g` vanishes at every cusp (`zero_g`): at the cusps of `Γ₀(31)` both theta series tend to 1;
  at the other cusps, inversion and equal covolumes give the result.
* The six cusp forms are `P_m = g·h_m` with `h = (g, θ₁, E 7, E 9, E 1, E 3)`, where
  `E j = 62 E₁^{1,φʲ}` and `φ(3) = ζ₁₀`. They are invariant under `Γ_Δ(31)` because
  `(d/31)² = (d/31) φʲ(d) = 1` on `Δ = {1, 5, 6, 25, 26, 30}`.
* The echelon basis is `x_i = Σ (cnum/620) P_m`. The six quadrics hold by the weight-four Sturm
  bound 54.

## Files

Generated (byte-for-byte reproducible by `./run_all.sh`; MD5 at the last check):

| file | MD5 |
| --- | --- |
| `Paper60/OpusBases/T1R9/GeoData.lean` | `b309e53e02c1e1dde81b100b4e6dd3f9` |
| `Paper60/OpusBases/T1R9/KData.lean` | `690a283e22cf1a17dae0653350caa365` |
| `Paper60/OpusBases/T1R9/Rank2Cert.lean` | `f094dbb8c743b745c11bf1a6e1ebfce5` |
| `Paper60/OpusBases/T1R9/FormsData.lean` | `dd7b67fa54fe9e82db17a95480242b80` |
| `Paper60/OpusBases/T1R9/RankData.lean` | `0590183e07aa626ef0f2533c51f20705` |

The generators run in this order (`run_all.sh`). The input is `../explore-t1/data_r9.sobj`, from
`../explore-t1/setup.sage r9`.

| script | output |
| --- | --- |
| `geo_compute.sage` | `Q_S`, `Ω`, the six Hessians |
| `geo_certs.sage` | pivots, syzygy/commutant/injectivity/annihilator certificates |
| `geo_k5b.sage` | rank-two locus of `N`: cofactors and the five points |
| `geo_k5c.sage` | the invariant on the ten lines, and the pentagon labelling |
| `geo_emit.sage` | `GeoData.lean` |
| `geo_kemit.sage` | `KData.lean` |
| `rank2_emit.sage` | `Rank2Cert.lean` |
| `forms.sage` | the forms data and the quadric check to `q⁵⁴` |
| `forms_emit.sage` | `FormsData.lean`, `RankData.lean` |

The intermediate `*.sobj` files are deleted after a run.

Hand-written modules: `K5`, `Geo`, `Quad`, `Syz`, `Skew`, `KChecks`, `Rank2`, `Lines`, `Inv`,
`Count`, `Theta`, `Char`, `Forms`, `Coords`, `Sections`, `Classification`.

## Checks (2026-12-19)

* `lake build Paper60.OpusBases.T1R9.Classification` succeeds.
* `lake env leanchecker -v` on all 21 modules exits 0.
* There is no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` or `extern`
  in the new modules.
* MD5 reproduction of the five generated files succeeds.
* Nothing outside `Paper60/OpusBases/T1R9/` and this directory was changed. The modules are not
  imported from `Paper60.lean` or `Audit.lean`.
