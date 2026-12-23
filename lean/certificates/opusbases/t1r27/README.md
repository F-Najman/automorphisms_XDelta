# Table 1, row 27: `X_Δ(54)`, `Δ = ⟨−1, 35⟩`, genus 10, `#Aut = 108`

Lean endpoint: `Paper60.OpusBases.T1R27.table1_row27_full_aut` in
`Paper60/OpusBases/T1R27/Classification.lean` (also `field_bound`: the function field has exactly
108 automorphisms). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Mathematics: `../explore-t1/README.md`, section "Row 27" (`overgroups.m`, `g2quot27.m`,
`g2quot27.log`). Written by Claude Opus 5.5, 2026-12-19.

## Generator

`sextics.py` (Python 3, standard library only, deterministic) writes
`Paper60/OpusBases/T1R27/SexticData.lean`: the two monic integral sextics of the genus-2
quotients, their six roots modulo `p` and the Möbius counts. The counts are recomputed in Lean by
`decide +kernel`; the Python count is only a cross-check.

| quotient | model | `p` | roots mod `p` | Möbius maps |
|---|---|---|---|---|
| `C/N₁` | `Y² = x⁶ − 20x³ + 64`, `x = w/t`, `Y = 2w³ + x³ − 8` | 31 | 8, 9, 14, 16, 18, 28 | 6 |
| `C/N₂` | `Y² = x⁶ + 34x³ + 1`, `x = tw`, `Y = 2w³ + 1 + x³` | 79 | 27, 41, 43, 63, 68, 74 | 6 |

(`t, w` are the coordinates of `X54.Model`, `t³(w³ − 8) + w³ + 1 = 0`. The first sextic is the
reversal of `64s⁶ − 20s³ + 1`, `s = t/w`, of the exploration README.)

Reproduce (from `lean/`):

```bash
python3 -I -B certificates/opusbases/t1r27/sextics.py > /tmp/SexticData.lean
md5sum /tmp/SexticData.lean Paper60/OpusBases/T1R27/SexticData.lean
# both 52c46a87d1a44f645824443edae86859
```

`md5sum sextics.py` = `202763f2ccb80b1bc1c0ba8b0a9936b4`.

## The argument as formalized

Let `G = Aut X_Δ(54)`, `M` its 108 modular automorphisms, `D` the deck group of the unramified
triple cover `X_Δ(54) → X₀(54)` (`TripleCovers.row27_cover`). By
`NearHurwitzWork.table1_row27_genus_card_aut_refined`, `|G| ∈ {108, 216, 324, 432}`.

1. **`Modular`.** The real normalizer of `Γ_Δ(54)` lies in `M_Δ` (Newman form with `h_Δ`), and
   `h_Δ = h(54) = 3` since `3⁴ ∤ 54`; Newman-form matrices normalize `Γ₀(54)`. So every modular
   automorphism descends to `X₀(54)` and normalizes `D`. The matrices `T = (1 1/3; 0 1)` and
   `U = (1 0; 18 1)` normalize `Γ_Δ(54)`; their automorphisms have order dividing 3 and do not
   commute (`U⁻¹T⁻¹UT = (−5 −2; 108 43)`, `43 ∉ Δ`).
2. **`Base`** (function field `ℂ(w, t)` of `X₀(54)`, `|Aut| = 36`). The ruling stabilizer has
   order 18, exactly three automorphisms fix `ℂ(w)`, some `ρ` exchanges the rulings. The subgroup
   `T = Fix(w³) = {(t, w) ↦ (αt, βw)}` has order 9, is normal and contains every element of order
   dividing 3. A normal subgroup `ℓ ≤ T` of order 3 fixes `w/t` or `tw` (conjugation by `ρ`
   rules out `α = 1` and `β = 1`).
3. **`Quot`.** The fixed field of such an `ℓ` is `ℂ(x, Y)` above (degree count against Artin's
   `[ℂ(w,t) : ℂ(w,t)^ℓ] = 3`), a genus-2 field with at most `2 · 6 = 12` automorphisms
   (`Branch.card_algEquiv_le`, `Lift.ncard_images_le_of_split`), and finitely many.
4. **`Restrict`.** For a finite normal `O ≤ Aut_ℂ(K)`: `|Aut_ℂ(K)| ≤ |O| · |Aut_ℂ(K^O)|`
   (restriction; Artin via `FixedPoints.toAlgHom_bijective`).
5. **`Descent`.** `Ψ : N(D) → Aut ℂ(w, t)` (descent) with `u^*π^* = π^*Ψ(u)`; for `O ⊴ G`,
   `|O| = 9`, `D ≤ O`, `Ψ(O)` a normal line of `T`: the fixed field of `O` is `π^*` of the fixed
   field of `Ψ(O)` (invariants of `D` are pullbacks, `Yang37.Descent.exists_pullback`), so
   `|G| ≤ 9 · 12 = 108`.
6. **`Group`** (pure group theory). With `P = Ψ⁻¹(T) ∩ M` (order 27, normal in `M`,
   nonabelian, centre `D`): for `|G| = 108` trivially, for `216, 324` the normal core of `M`
   contains `P`, so `P` and its centre `D` are normal; for `432`, `n₃ ∈ {1, 4}`, and `n₃ = 4`
   yields `O = core(N(P)) ∩ P ⊴ G` of order 9 with `D ≤ O ≤ P`, excluded by 5.
7. **`Classification`.** `D ⊴ G`, so `TripleCovers.row27_of_normal` with `X54.full54` gives
   `|G| = 108`, all modular.

The SmallGroups computations of the exploration (`overgroups.m`, `agl23.m`) are not used.

## Checks (2026-12-19)

* `lake build Paper60.OpusBases.T1R27.Classification`: success; `#print axioms` on
  `field_bound` and `table1_row27_full_aut`: `[propext, Classical.choice, Quot.sound]`.
* `lake env leanchecker -v Paper60.OpusBases.T1R27.<M>` exits 0 for
  `M ∈ {Group, Base, SexticData, Quot, Restrict, Modular, Descent, Classification}`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` in
  `Paper60/OpusBases/T1R27/`.
