# Table 1, zero-based row 20: the genus-five curve at level 45

`Paper60.table1_row20_genus_full_aut` ([Classification](Classification.lean)) proves that for
Δ = ⟨−1, 34, 44⟩, X_Δ(45) has genus 5 and exactly 48 analytic automorphisms, all of them modular. The
statement uses the literal `NormalizerLean.Table1.entries (20 : Fin 42)`. It is obtained by applying
`row20_of_field_bound` ([Starter](Starter.lean), Codex's packet, unchanged) to

```lean
theorem Paper60.Row45.field_bound : Nat.card (K45 ≃ₐ[ℂ] K45) ≤ 48
```

There are no hypotheses. `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for both
endpoints ([axioms.log](../../certificates/row45/axioms.log)).

## The cusp forms ([FormsModular](FormsModular.lean), [Translation](Translation.lean), [FormsJet](FormsJet.lean))

- **The four eta products.** In divisor order 1, 3, 5, 9, 15, 45 they are `f = η₁η₃η₅η₁₅`,
  `g = f(3τ)`, `u = η₃³η₁₅` and `v = η₃η₁₅³`. Each is a weight-two cusp form on Γ_Δ(45); its
  nebentypus is checked on the generators −1, 34, 44, 1 of Δ. `u` and `v` have the quadratic
  character of conductor 5, which is trivial on Δ (the units ≡ ±1 mod 5).
- **Translations by thirds normalize Γ_Δ(45)** (`G45_le_conj_third`). For γ in Γ_Δ(45) we have
  9 ∣ c, and conjugation changes d by a multiple of c/3, hence by a multiple of 15. Membership in
  Δ depends only on d mod 15. It follows that `x = f|_{n≡1 (3)}` and `y = f|_{n≡2 (3)}` are cusp
  forms on Γ_Δ(45) (`residueCuspForm`).
- **The five sections (x, y, z = g, u, v)** have the coefficients 0–48 listed in
  [JetData](JetData.lean) (`qExpansion_etaForm`). The eta coefficients are certified by packed Euler
  divisions ([FormsEuler](FormsEuler.lean)).

## Relations, ranks and poles ([Jets](Jets.lean), [Rank](Rank.lean), [Poles](Poles.lean))

- **Relations.** `etaForm_quadrics` gives x² + 4yz = u², xy + 2z² = −uv and y² + 4xz = 5v² on ℍ, by
  the weight-four Sturm bound (index 144, coefficients 0–48).
- **Ranks.**
  - `etaForm_independent`: the five sections are independent (minor on coefficients 1, 2, 3, 4, 8).
  - `etaForm_products_independent`: so are the twelve products that omit u², uv and v².
- **Poles.** `denom_order`: u has order 2 at the cusps over base denominators 1, 3, 9 and order 1
  elsewhere. Widths agree with Γ₀(45) (`L45.cusp_stabilizer_le`), and each base cusp has two
  preimages. The ratios f/u therefore lie in L(D) for a divisor D of degree 8 = 2g − 2 (`ratio_mem`).

## The net ([ZDisc](ZDisc.lean), [ZKernel](ZKernel.lean), [ZNetBound](ZNetBound.lean), [QNet](QNet.lean), [Convert](Convert.lean))

- **Discriminant.** With Z_r = r(x + ry + 2r²z), r = 1, ω, ω², the net is Codex's `net ω t`. Its
  discriminant is t₀t₁t₂·Q(t) (`det_net`).
- **At most six projective classes (`disc_monomial`).** An invertible B preserving the
  discriminant up to a scalar is a scalar times a permutation matrix:
  - On a coordinate plane, Q∘B cannot vanish. Its Gram matrix BᵀSB would have a zero 2 × 2 block,
    hence determinant 0, while det(BᵀSB) = −1350·det(B)².
  - So some row of B is supported on one column. Invertibility makes the supports a permutation.
  - The mixed coefficients of Q, at the four sign vectors, force the three entries to be equal.
- **At most eight kernel classes (`scalar_of_kernelLabel_eq`).** The simultaneous isometries of
  the three generators commute with three explicit matrices T_r, where N T_r = 3N_r. Hence they
  are diag(a, b, c, p, p) with a² = b² = c² = p² = 1.
- **Count.** `card_le_forty_eight` gives 6 · 8 = 48.
- **Completeness and transport** (`quad_complete`, `net_transport`) are proved in the coordinates
  (x, y, z, u, v), with the twelve independent products.
- **Change of coordinates** (`conj_net`). Ptᵀ (znet t) Pt = qnet(Mt t), and Pt and Mt have
  explicit inverses. This moves the action to the Z-net.

## On the curve ([Classification](Classification.lean))

The coordinates are r = (x/u, y/u, z/u, 1, v/u).
- `r_independent`, `products_r_independent` and `r_quadrics` hold.
- The coordinates generate the function field, so the action is faithful. The normalization
  r₃ = 1 fixes the scalar.
- `Row30.canonical_action` supplies the projective action of every field automorphism.

## Replay

From `lean/`:

```bash
ulimit -s 262144
python3 certificates/row45/verify.py --lean /tmp/JetData.lean && cmp /tmp/JetData.lean Paper60/Row45/JetData.lean
python3 -B certificates/row45/forms.py   # rewrites FormsData.lean and FormsEuler.lean byte for byte
lake build Paper60.Row45.Classification
for m in FormsData JetData FormsEuler FormsModular Translation FormsJet QNet Jets Rank PolesRatios \
    PolesOrders Poles Starter ZDisc ZKernel ZNetBound Convert Classification; do
  lake env leanchecker Paper60.Row45.$m; done
```

- `lake env leanchecker` passes on all eighteen modules ([leanchecker.log](../../certificates/row45/leanchecker.log)).
- No `sorry`, `admit`, `native_decide`, axioms or `implemented_by`.

[verify.py](../../certificates/row45/verify.py) and [Starter](Starter.lean) are Codex's packet files, copied
unchanged. [forms.py](../../certificates/row45/forms.py) is new. Python is used only to generate data. Lean
checks every claim.
