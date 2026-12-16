# Opus bases shift, 16 December 2026

[Integration and current status](../../notes/2026-12-16-bases-integration.md) include the order-eight cover at index 15 and the arithmetic transfers. The following describes the original batch.

Branch `claude/paper60-opus-bases` from `9210103`, local commits only. Lean 4.37.0-rc1, Mathlib
`31ce06eaadf4`, pinned dependencies of this repository. Everything is in `lean/Paper60/OpusBases/`
and `lean/certificates/opusbases/`, namespace `Paper60.OpusBases`. Written by Claude Opus 5.5.

## Results

The statements concern compact analytic curves `X_Δ(N)` of `gammaDelta N Δ`. For `Δ = ⊤`
(`X₀(N)`) they use the existing target `X0Batch.Full N g m`: genus `g`, exactly `m` automorphisms,
every automorphism modular; Table 2 rows use the same three conclusions for `X_Δ(N)`. The axioms of
every endpoint are `propext`, `Classical.choice` and `Quot.sound` (`All.lean` prints 53 of them).

Summary: full groups of `X₀(N)` for N = 22, 23, 28, 30, 33, 35, 40; exact orders (all modular) for
Table 2 rows 2, 7, 11, 12, 22, 24, 26; narrowed candidate lists for Table 2 rows 17–20, 23, 25, 27
and Table 1 row 12; genus-two models at 26, 29, 31, 50 complete up to the forms; Table 1 rows 6, 7
and 15 have their base hypotheses discharged.

| Theorem | Statement | Method |
|---|---|---|
| `Level40.X0_40_full_aut` ([Curve40](../../Paper60/OpusBases/Curve40.lean)) | `Full 40 3 16` | Octic model from the row-15 plus eta quotients |
| `Level40.X0_40_all_modular` | `∀ a, IsModular a` at level 40 | The `hbase` input of `table1_row15_genus_full_aut_of_base` |
| `Bases.table1_row15_of_commute`, `Bases.table1_row6_of_normal` ([Bases](../../Paper60/OpusBases/Bases.lean)) | Rows 15 and 6 of Table 1 from centrality, respectively normality, of the deck group alone | `OpusFour.Row15.row15_of_commute`, `OpusFour.TripleCovers.row6_of_normal` with the new bases |
| `L22.X0_22_full_aut` ([L22Full](../../Paper60/OpusBases/L22Full.lean)) | `Full 22 2 4` | Sextic, eta basis |
| `L28.X0_28_full_aut` ([L28Full](../../Paper60/OpusBases/L28Full.lean)) | `Full 28 2 12` | Sextic, eta basis; its `.2.2` is the `hbase` of `row7_of_cusp_tests` |
| `O30.X0_30_full_aut` ([O30Full](../../Paper60/OpusBases/O30Full.lean)) | `Full 30 3 8` | Octic, eta quotients with `fh = g²` |
| `O33.X0_33_full_aut` ([O33Full](../../Paper60/OpusBases/O33Full.lean)) | `Full 33 3 4` | Octic, eta quotients with `fh = g²` |
| `O35.X0_35_full_aut` ([O35Full](../../Paper60/OpusBases/O35Full.lean)) | `Full 35 3 4` | Octic, eta quotients with `fh = g²` |
| `H23.X0_23_full_aut` ([H23Full](../../Paper60/OpusBases/H23Full.lean)) | `Full 23 2 2` | Sextic, `f = η₁²η₂₃²`, `g = T₂ f` |
| `T2Row2.table2_row2_full` ([T2Row2](../../Paper60/OpusBases/T2Row2.lean)) | Table 2 row 2, `X_Δ(75)`, `Δ = ⟨−1, 4⟩`: genus 9, exactly 120 automorphisms, all modular | `g = (1/√3)[[3, −1/5], [15, 0]]` normalizes `Γ_Δ(75)`, has order 6 and fixes `(3 + i√3)/30`; at 240 the only signature is `(2, 3, 10)` |
| `T2Row24.table2_row24_full`, `T2Row26.table2_row26_full` ([T2Row24](../../Paper60/OpusBases/T2Row24.lean), [T2Row26](../../Paper60/OpusBases/T2Row26.lean)) | Table 2 rows 24 and 26 (`X_Δ(200)`, genus 37 and 73): exactly 480 and 960 automorphisms, all modular | Translation by `1/10` normalizes `Γ_Δ(200)`, has order 10 and fixes `∞`; at 1440 and 2880 the only signature is `(2, 4, 5)`. Generator `trans.py ROW` |
| `S26.full_of_relation`, `S29.…`, `S31.…`, `S50.…` ([S26Model](../../Paper60/OpusBases/S26Model.lean) etc.) | For `N = 26, 29, 31, 50`: if `x` is transcendental in the function field of `X₀(N)` and `y² = F*(x)` (the monic reversal of the supplied sextic; `x = f/g`, `y = W/g³` for the relation `W² = f⁶F(g/f)`), then `X0Batch.Full N 2 m` with `m = 4, 2, 2, 4`. Also `squarefree`, `stab` (counts 2, 1, 1, 2 at `p = 107, 173, 47, 59`) and `card_fieldAut_le` | `Hyper.full_of_model`; only the forms and the relation are missing (no eta-quotient forms in `M₂(Γ₀(N))`). Generator `sexmodel.py N` |
| `T2Row7.table2_row7_full` ([T2Row7](../../Paper60/OpusBases/T2Row7.lean)) | Table 2 row 7 (`X_Δ(100)`, `Δ = ±1 mod 20`, genus 31): exactly 240 automorphisms, all modular | `G = [[4, 3/10], [−30, −2]]`, conjugate by `A = [[−1, 0], [10, −1]]` to `τ ↦ τ + 3/10`, normalizes `Γ_Δ(100)`, induces an automorphism of order 20 and fixes the cusp `−1/10`; the signatures at 480, 720, 1200, 1440 have no period divisible by 20. Generator `row7.py` |
| `T2Row17Inf.candidates'` … `T2Row20Inf.candidates'` (with `T2Row17T` … `T2Row20T`) | Table 2 rows 17–20 (`X_Δ(175)`): `[120, 240, 480, 840]`, `[360, 720, 1440, 2520]`, `[240, 480, 960, 1680]`, `[720, 1440, 2880, 5040]` (360, 1080, 720, 2160 excluded) | `trans.py ROW` (translation by `1/5`, order 5, fixing `∞`); `stabinf.py ROW`: `fix_inf` (normalizer elements fixing `∞` are `±[[1, i/5], [0, 1]]`), `hstab`, and `StabIndex.card_ne` with `e = 90`, `5·n < m·90` |
| `X96T.orderOf_tAut`, `X96T.tAut_x0` ([X96T](../../Paper60/OpusBases/X96T.lean), interface [G96](../../Paper60/OpusBases/G96.lean) from `g0.py 96`) | On `X₀(96)` the translation `τ ↦ τ + 1/4` is a modular automorphism of order 4 (modulo `Γ₀(96)`) fixing the cusp `∞` (queue item N9612) | `trans.py 96` (translation-only mode). With `Sig96` it excludes no candidate (every filter contains 4 or 8), and the stabilizer-index inequality fails at 128, 192, 320, 384 |
| `X56T`, `X60T`, `X120T` (`orderOf_tAut`, `tAut_x0`; interfaces `G56`, `G60`, `G120` from `g0.py N`) | On `X₀(56)`, `X₀(60)`, `X₀(120)` the translation by `1/2` is a modular automorphism of order 2 fixing `∞` (queue items B5602, B6002, B12002) | `trans.py N`. Order 2 filters nothing (B·03 blocked) |
| `X42W.orderOf_uW`, `X42W.uW_fixed` ([X42W](../../Paper60/OpusBases/X42W.lean), interface `G42`) | On `X₀(42)` the `w₃`-type matrix `(1/√3)[[−9, −2], [42, 9]]` induces a modular involution fixing the image of `(−9 + i√3)/42` (queue item B4202) | Hand-written; `conj_mem` with integral conjugates. Order 2 filters nothing (B4203 blocked) |
| `StabIndex.card_ne`, `StabIndex.card_stab` ([StabIndex](../../Paper60/OpusBases/StabIndex.lean)) | For any `X_Δ(N)`: `#Stab(x) = e(x)`; and if the modular stabilizer of `x` is `⟨u⟩` (`hstab`, `1 < ord u`) and `ord u · n < m·e` for every `e ∈ S` divisible by `ord u`, then `#Aut ≠ n` (no normality needed: `relIndex ≤ index`) | Generalizes `T2Row22Stab.card_ne_1344`; re-derived for row 22 as `T2Row22Hstab.card_ne_1344'` |
| `T2Row22Hstab.table2_row22_full` ([T2Row22Hstab](../../Paper60/OpusBases/T2Row22Hstab.lean)) | **Table 2 row 22 (`X_Δ(196)`, genus 109): exactly 672 automorphisms, all modular** | `hstab` proved: a modular automorphism fixing `x0 = 1/14` is `normalizerAut g` with `g·(1/14) = γ·(1/14)` (`cuspOrbitMk_eq_iff`); the lift `γ̂⁻¹ĝ` is `±M(j)` by `T2Row22Core.fix_eq`, and `M(j) = G^r·M(28q)` with `M(28q) ∈ Γ_Δ(196)`, so the automorphism is `uAut^r`. Then `T2Row22Stab.table2_row22_full_of_stab`. Hand-written |
| `T2Row22Stab.table2_row22_full_of_stab` ([T2Row22Stab](../../Paper60/OpusBases/T2Row22Stab.lean)) | Table 2 row 22: genus 109, exactly 672 automorphisms, all modular, **assuming `hstab`**: every modular automorphism fixing the cusp `x0 = 1/14` is a power of `uAut` | At 1344 the signature is `(2,3,168)`; `28 ∣ e(x0)` gives `e(x0) = 168 = #Stab(x0)` (`card_S`, via `PlaceStab.card_stabilizer_eq_ramificationIdx`); the modular subgroup is normal of index 2, so it meets `Stab(x0)` in ≥ 84 elements, but `#⟨uAut⟩ = 28`. Hand-written |
| `T2Row22Core.fix_eq` ([T2Row22Core](../../Paper60/OpusBases/T2Row22Core.lean)) | The algebraic core of `hstab`: if `h ∈ SL(2, ℝ)` normalizes `Γ_Δ(196)` and fixes `1/14`, then `h = ±M(j)`, `M(j) = [[1 − j, j/14], [−14j, 1 + j]] = A·T_{j/14}·A⁻¹`, `j ∈ ℤ` | Conjugating `G^28` by `h^{±1}` gives `2α², 2α⁻² ∈ ℤ` (`α = a + 14b`) with lower-right entries `1 + 14m ∈ Δ` and `15 ∉ Δ`, so `α = ±1`; conjugating `[[1, 1], [0, 1]]` gives `a², (14b)² ∈ ℤ`, so `14b ∈ ℤ`. Hand-written |
| `T1Row12Cusp.candidates'` ([T1Row12Cusp](../../Paper60/OpusBases/T1Row12Cusp.lean)) | Table 1 row 12 (`X_Δ(36)`, genus 7): `#Aut ∈ [36, 72, 108, 144]` (180, 216, 288, 504 excluded) | `G = [[-2, 1/2], [-18, 4]]` fixes the cusp `1/6`, order 6; the excluded orders have signatures `(2,3,10)`, `(2,3,9)`, `(2,3,8)`, `(2,3,7)`. `cusp.py 12 T1` |
| `T2Row22Cusp.candidates'`, `T2Row23Cusp.candidates'`, `T2Row25Cusp.candidates'`, `T2Row27Cusp.candidates'` | Table 2 candidate lists narrowed: row 22 (`X_Δ(196)`) to `[672, 1344]` (2016 excluded); rows 23, 25 (`X_Δ(200)`) to `[240, 480, 720, 960, 1440]` (1680, 3360 excluded); row 27 to `[480, 960, 1440, 1920, 2880]` (3360, 6720 excluded) | Parabolic `G = A·[[1, s], [0, 1]]·A⁻¹` fixing the cusp `1/14` (`s = 1/14`, order 28) or `1/10` (`s = 2/5`, order 10). Generator `cusp.py ROW` |
| `T2Row11.table2_row11_full`, `T2Row12.table2_row12_full` ([T2Row11](../../Paper60/OpusBases/T2Row11.lean), [T2Row12](../../Paper60/OpusBases/T2Row12.lean)) | Table 2 rows 11 and 12 (`X_Δ(147)`, genus 33 and 65): exactly 336 and 672 automorphisms, all modular | As for row 2 with `p = 7`: `g = (1/√3)[[3, −1/7], [21, 0]]` of order 6 fixes `(3 + i√3)/42`; the larger candidates have signatures `(2,3,14)` and `(2,3,7)`. Generator `ell6.py ROW` |
| `Deck96Conj.fricke_conj_deck` ([Deck96Conj](../../Paper60/OpusBases/Deck96Conj.lean)) | Fricke conjugate of `deck96` is `half` (`τ ↦ τ + 1/2`) | `W M W⁻¹ = T⁻¹` in `SL₂(ℝ)`, `T² ∈ Γ₀(96)` |
| `Deck96Conj.deck96_ne_half`, `Deck96Conj.not_normal` | `deck96 ≠ half`; `{1, deck96}` is not normal in the modular group | `M⁻¹T` has the entry `1/2` |
| `Descent96.over_eq`, `Descent96.descends_of_commute` ([Descent96](../../Paper60/OpusBases/Descent96.lean)) | Automorphisms over X₀(48) are `1`, `deck96`; commuting ones descend | Port of `Row48Hecke/Cover` and `Row38/Cover` |
| `Descent96.card_centralizer_le` | `#C(deck96) ≤ 96` | Descent and `X0Aut.X0_48_full_aut` (order 48) |
| `Sig96.ramificationIdx_mem` ([Sig96](../../Paper60/OpusBases/Sig96.lean)) | Ramification indices at orders 128, 192, 320, 384: `[2,4,8]`, `[2,3,4,6,12]`, `[2,4,5]`, `[2,3,8]` | `NearHurwitzWork.branch_mem` with kernel triple checks |

## Method

For a hyperelliptic `X₀(N)` of genus `g ≥ 2`:

1. **Forms.** Two weight-two cusp forms `f, g` on `Γ₀(N)` with integral q-expansions, certified
   through the Sturm length by Euler-product certificates (`etaCoeff_of_stages`). The character
   of each eta quotient is shown trivial on all of `(ℤ/N)ˣ`. At level 23, the second form is the
   Hecke image `T₂ f`, with `aₘ(T₂f) = a₂ₘ(f) + 2a_{m/2}(f)` (`H23.Q1_heckeH`, trivial diamond).
2. **Wronskian identity.** `W = f·ϑg − g·ϑf` (Serre derivatives; the `E₂` terms cancel, so
   `W = f·Dg − g·Df` with `D = q d/dq`). The identity `W² = f^{2g+2} P(g/f)` (genus 2, weight 12) or
   `f²W² = f^{8} P(g/f)` (genus 3, weight 16) is proved by the Sturm bound. Every product table is
   kernel-checked against the convolution of its factors.
3. **Model.** `x` and `y` are ratios of forms of equal weight by powers of a nonvanishing eta
   quotient (`Hyper.ratioMF`). The relation holds pointwise on `ℍ`, hence in the meromorphic
   function field (`Hyper.ext_onInterior`, `Hyper.aeval_apply_of_eq_coe`). The model polynomial
   is monic integral, possibly after reversal (`x ↦ 1/x`).
4. **Generation.** `Hyper.adjoin_eq_top_of_genus`: the genus of `ℂ(x, y)` (`QuadraticMobius.Model.genus`)
   equals the genus of `X₀(N)` (`X0Batch.k_genus`), so Riemann–Hurwitz forces equality.
5. **Branch preservation.** `Branch.mobOn_of_model`: for an even-degree squarefree model, the
   Möbius map of an automorphism is finite at every root and permutes the roots. From `p∘m = v²p`
   in `K(X)`, after clearing denominators the root multiplicity at a root of `p` is odd on one side.
   `Branch.card_algEquiv_le` gives `#Aut ≤ 2 · #(Möbius permutations of the roots)`.
6. **Reduction.** `Lift.exists_lift`: the complex roots of a monic `P ∈ ℤ[X]` that splits into
   distinct linear factors modulo `p` lie in the algebraic integers of `ℂ`, and reduce, modulo a
   maximal ideal above `p` (lying over), to the given residues in a residue field containing `𝔽_p`.
   `Lift.stabCountF_map` transfers the stabilizer count along `𝔽_p → k`, and
   `Lift.ncard_images_le_of_split` with `OpusFour.Mobius.ncard_images_le_reduction` bounds the
   complex Möbius permutations by the count modulo `p`. That count is computed by kernel `decide`.
7. **Conclusion.** `Hyper.full_of_model` combines these with the existing modular counts and
   `X0Batch.full_of_le`.

| Level | Forms (eta exponents in divisor order) | Model | `p` | Count | Bound |
|---:|---|---|---:|---:|---:|
| 40 | `f = b + c`, `g = b` (row-15 plus forms) | `Y² = P(s)`, `P = x⁸+8x⁶−2x⁴+8x²+1` | 29 | 8 | 16 |
| 22 | `η₁²η₁₁² + 2η₂²η₂₂²`, `η₂²η₂₂²` | reversed packet sextic | 47 | 2 | 4 |
| 28 | `η₁η₂η₇η₁₄ + η₂η₄η₁₄η₂₈`, `η₂η₄η₁₄η₂₈` | reversed packet sextic | 23 | 6 | 12 |
| 30 | `(−1,1,3,3,−1,−1,−1,1)`, `(−1,2,2,2,−1,−1,−1,2)` | reversed octic | 19 | 4 | 8 |
| 33 | `η₁²η₁₁²`, `η₁η₃η₁₁η₃₃` | reversed octic | 53 | 2 | 4 |
| 35 | `η₅²η₇²`, `η₁η₅η₇η₃₅` | reversed octic | 71 | 2 | 4 |
| 23 | `η₁²η₂₃²`, `T₂(η₁²η₂₃²)` | `x⁶−2x⁵−23x⁴−50x³−58x²−32x−11` | 59 | 1 | 2 |

## Files

* General: `Branch`, `Lift`, `Hyper`, `Octic40` (supplied, unchanged), `All` (imports and axiom checks).
* Table 2 rows 2, 7, 11, 12, 24, 26: `T2Row7` (from `row7.py`; narrowings `T2Row{22,23,25,27}Cusp` from `cusp.py`), `T2Row2`, `T2Row11`, `T2Row12` (from `ell6.py`), `T2Row24`, `T2Row26` (from `trans.py`).
* X₀(96): `Deck96Conj` (queue items N9602, N9603), `Descent96` (N9601, N9606, N9607, N9610), `Sig96` (N9614).
* Level 40: `Euler40`, `Rel40Data`, `Rel40Checks`, `Forms40`, `Curve40`, generated in part by
  `level40.py`.
* Levels 22 and 28: `L22Data`, `L22Full`, `L28Data`, `L28Full` from `sextic.py N`.
* Levels 30, 33 and 35: `O30Data`, `O30Full`, … from `octic.py N`.
* Level 23: `H23Data`, `H23Full` from `hecke2.py 23`.

Python only generates data and Lean text. Sage was used to find the forms, the octics and the
primes (scratch scripts outside the repository); every claim is checked in Lean.

## Replay

The [sextic inputs](sextics.tsv) are tracked here. To reproduce them from `lean/` with Sage, run `sage -python certificates/opusbases/sextics.py | diff -u certificates/opusbases/sextics.tsv -`. These data give candidate equations. The identification with the curve needs its own proof.

From `lean/`:

```bash
ulimit -s 262144
export LEAN_NUM_THREADS=3
python3 -B certificates/opusbases/level40.py
for N in 22 28; do python3 -B certificates/opusbases/sextic.py $N; done
for N in 30 33 35; do python3 -B certificates/opusbases/octic.py $N; done
for R in 11 12; do python3 -B certificates/opusbases/ell6.py $R; done
python3 -B certificates/opusbases/row7.py
for R in 22 23 25 27; do python3 -B certificates/opusbases/cusp.py $R; done
python3 -B certificates/opusbases/cusp.py 12 T1
for N in 26 29 31 50; do python3 -B certificates/opusbases/sexmodel.py $N; done
for N in 42 56 60 96 120; do python3 -B certificates/opusbases/g0.py $N; done
for R in 24 26 17 18 19 20 96 56 60 120; do python3 -B certificates/opusbases/trans.py $R; done
for R in 17 18 19 20; do python3 -B certificates/opusbases/stabinf.py $R; done
python3 -B certificates/opusbases/hecke2.py 23
git diff --stat -- Paper60/OpusBases   # the generators reproduce the checked-in files
lake build Paper60.OpusBases.All
for m in Octic40 Branch Lift Euler40 Rel40Data Rel40Checks Forms40 Curve40 Hyper L22Data L22Full \
  L28Data L28Full O30Data O30Full O33Data O33Full O35Data O35Full H23Data H23Full Deck96Conj Descent96 Sig96 S26Model S29Model S31Model S50Model T2Row2 T2Row7 T2Row22Cusp T2Row23Cusp T2Row25Cusp T2Row27Cusp T1Row12Cusp T2Row22Stab T2Row22Core T2Row22Hstab StabIndex G96 X96T G56 X56T G60 X60T G120 X120T G42 X42W T2Row17T T2Row17Inf T2Row18T T2Row18Inf T2Row19T T2Row19Inf T2Row20T T2Row20Inf T2Row11 T2Row12 T2Row24 T2Row26 Bases All; do
  lake env leanchecker -v Paper60.OpusBases.$m
done
```

The longest compiles are `Rel40Checks` (about 5 minutes) and `O30Data` (about 10 minutes, the
weight-16 tables at Sturm length 97). The kernel replay of `Rel40Checks` peaks at about 36 GB.

## Open

* **X₀(96)** (Table 1 row 37). All 16 cusps form one orbit of the order-64 modular group, with
  stabilizer `C₄` (translation by `1/4`), and elliptic elements of normalizers have order at most 4.
  So no modular element of order 8 has a fixed point, and `NearHurwitzWork.card_ne_of_fixed`
  excludes none of 128, 192, 320, 384. `Deck96Conj` certifies that the Fricke conjugate of
  `deck96` is the different modular involution `half`, so descent along X₀(96) → X₀(48) applies
  only to the centralizer; `Descent96.card_centralizer_le` gives `#C(deck96) ≤ 96`. Since `deck96`
  has eight fixed points, the fixed-point count of an involution then forces (informal, UNVERIFIED in Lean) `#C(deck96) ∈ {16, 64}`
  at order 384 (signature `(2,3,8)`) and `∈ {16, 32}` at 320 (`(2,4,5)`). No order is excluded
  yet. The next input is the explicit structure of the order-64 modular group (centralizers,
  conjugacy classes, elliptic elements of order four) for a centralizer gap as at level 128.
* **Genus two at 26, 29, 31, 50 and genus three at 39.** The model half is done (`S26Model` …
  `S50Model`: `full_of_relation` gives `X0Batch.Full N 2 m` from any transcendental `x` with
  `y² = F*(x)`). Missing are the forms: `S₂(Γ₀(N))` contains no eta quotient, and there are not even
  holomorphic weight-two eta quotients with trivial character (searched with exponents up to ±10).
  A basis would need weight-one Eisenstein products (Tau Ceti `normalizedCharE1MF`, as in
  `NextCountsWork/L21Eis`) or theta series. Level 26 is the base of Table 1 row 4.
* **Row 7.** The base hypothesis is now proved; the cusp tests `CuspTests 28 Ramified28.Da u5 3 (X+2) X`
  still need a minus-space basis for the character `(28/·)` and a dimension module as in
  `OpusFour/Row15/DimensionX`.
* **Table 2 and Table 1, remaining rows.** Closed here: Table 2 rows 2, 7, 11, 12, 22, 24, 26.
  Two methods were used: `card_ne_of_fixed` (a modular automorphism of order `o` with a fixed point
  excludes every order whose signatures have no period divisible by `o`) and the stabilizer-index
  argument (`StabIndex.card_ne`: if the modular stabilizer of `x` is exactly `⟨u⟩`, an order `n` is
  excluded when `ord u · n < m·e` for every admissible ramification index `e` divisible by `ord u`).
  The second needs `hstab` for the chosen point. At a cusp `A∞` it reduces to matrix algebra
  (`T2Row22Core.fix_eq`: normalizer elements fixing the cusp are `±A·T_s·A⁻¹`, with `s` in the
  lattice of the parabolic generator) plus the cusp-orbit transport of `T2Row22Hstab.hstab`.

  Survey (Sage, UNVERIFIED in Lean): parabolic normalizer elements `A·T_s·A⁻¹` at every cusp `a/c`,
  `c ∣ N`, `s = j/h`, `h ∣ 2N`, and elliptic elements `(1/√e)[[ae, b/h], [cN/h, de]]` with entries in
  `[−5, 5]`. The cusp stabilizers have order 5 at Table 2 rows 9, 10, 13, 14, 17–20, and order 5 or
  10 at rows 23, 25, 27. Elliptic image orders are at most 3. The remaining candidates have a
  signature with a period divisible by these orders: rows 9, 10 (`(2,4,10)`), 13, 14 (`(2,4,10)`,
  `(2,3,60)`), 17–20 (`(2,3,20)`, `(2,3,10)`). Candidates with `6K ≥ n` are outside `branch_mem`.
  Done for rows 17–20 at the cusp `∞` (`T2Row17Inf` … `T2Row20Inf`: 360, 1080, 720, 2160 excluded);
  no other candidate of the open rows satisfies `ord u · n < m·e` for the stabilizers found. On Table 1 only row 12 narrows (cusp `1/6`,
  order 6: `[36, 72, 108, 144]`); rows 3–7, 9, 15, 18, 19, 27–29, 32, 37, 38 have cusp stabilizers of
  order at most 4 or none that help. At the bases 42, 56, 60, 120 every modular stabilizer found has
  order 2, and every candidate above `6K` has a period-2 branch point; at 96 the cusp stabilizers
  have order dividing 4. These need a different argument (normal core, coset action, or explicit
  models).
* The bases at 42, 56, 60 and 120 are not hyperelliptic. A canonical-net argument as for rows 8
  and 11 (`Row30`, `Row33`) is the natural route.
