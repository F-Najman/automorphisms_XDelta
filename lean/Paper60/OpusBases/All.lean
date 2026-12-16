import Paper60.OpusBases.Octic40
import Paper60.OpusBases.Branch
import Paper60.OpusBases.Lift
import Paper60.OpusBases.Euler40
import Paper60.OpusBases.Rel40Data
import Paper60.OpusBases.Rel40Checks
import Paper60.OpusBases.Forms40
import Paper60.OpusBases.Curve40
import Paper60.OpusBases.Hyper
import Paper60.OpusBases.L22Data
import Paper60.OpusBases.L22Full
import Paper60.OpusBases.L28Data
import Paper60.OpusBases.L28Full
import Paper60.OpusBases.O30Data
import Paper60.OpusBases.O30Full
import Paper60.OpusBases.O33Data
import Paper60.OpusBases.O33Full
import Paper60.OpusBases.O35Data
import Paper60.OpusBases.O35Full
import Paper60.OpusBases.H23Data
import Paper60.OpusBases.H23Full
import Paper60.OpusBases.Deck96Conj
import Paper60.OpusBases.Descent96
import Paper60.OpusBases.Sig96
import Paper60.OpusBases.X96T
import Paper60.OpusBases.X56T
import Paper60.OpusBases.X60T
import Paper60.OpusBases.X120T
import Paper60.OpusBases.X42W
import Paper60.OpusBases.T2Row2
import Paper60.OpusBases.T2Row24
import Paper60.OpusBases.T2Row26
import Paper60.OpusBases.T2Row11
import Paper60.OpusBases.T2Row12
import Paper60.OpusBases.T2Row7
import Paper60.OpusBases.S26Model
import Paper60.OpusBases.S29Model
import Paper60.OpusBases.S31Model
import Paper60.OpusBases.S50Model
import Paper60.OpusBases.T2Row22Cusp
import Paper60.OpusBases.T2Row23Cusp
import Paper60.OpusBases.T2Row25Cusp
import Paper60.OpusBases.T2Row27Cusp
import Paper60.OpusBases.T1Row12Cusp
import Paper60.OpusBases.T2Row22Stab
import Paper60.OpusBases.T2Row22Core
import Paper60.OpusBases.T2Row22Hstab
import Paper60.OpusBases.StabIndex
import Paper60.OpusBases.T2Row17Inf
import Paper60.OpusBases.T2Row18Inf
import Paper60.OpusBases.T2Row19Inf
import Paper60.OpusBases.T2Row20Inf
import Paper60.OpusBases.Bases
import Paper60.OpusBases.G120
import Paper60.OpusBases.G42
import Paper60.OpusBases.G56
import Paper60.OpusBases.G60
import Paper60.OpusBases.G96
import Paper60.OpusBases.T2Row17T
import Paper60.OpusBases.T2Row18T
import Paper60.OpusBases.T2Row19T
import Paper60.OpusBases.T2Row20T
import Paper60.OpusBases.X42.Classification
import Paper60.OpusBases.X42.Row18
import Paper60.OpusBases.X56.Classification
import Paper60.OpusBases.X56.Row28

/-! # Opus bases shift, 16 December 2026

Full automorphism groups of hyperelliptic `X₀(N)` from explicit models:
`Level40.X0_40_full_aut : X0Batch.Full 40 3 16` (and `X0_40_all_modular`, the base hypothesis of
the Table 1 row 15 companion theorem), `L22.X0_22_full_aut : Full 22 2 4`,
`L28.X0_28_full_aut : Full 28 2 12` (base hypothesis of row 7), `O30.X0_30_full_aut : Full 30 3 8`,
`O33.X0_33_full_aut : Full 33 3 4`, `O35.X0_35_full_aut : Full 35 3 4`,
`H23.X0_23_full_aut : Full 23 2 2` (second form `T₂(η₁²η₂₃²)`).

X₀(96): `Deck96Conj.fricke_conj_deck` and `Deck96Conj.deck96_ne_half` (the Fricke conjugate of the
deck involution over X₀(48) is translation by 1/2, a different modular involution);
`Descent96.over_eq` (the automorphisms over X₀(48) are 1 and `deck96`), `Descent96.descends_of_commute`
and `Descent96.card_centralizer_le` (the centralizer of `deck96` has at most 96 elements);
`Sig96.ramificationIdx_mem` (the Riemann–Hurwitz ramification filters at orders 128, 192, 320, 384).

Table 2, row 2: `T2Row2.table2_row2_full` (`X_Δ(75)`, `Δ = ⟨−1, 4⟩`: genus 9, exactly 120
automorphisms, all modular; an elliptic normalizer element of order six excludes 240); `T2Row24.table2_row24_full` (480) and
`T2Row26.table2_row26_full` (960) on `X_Δ(200)`, where translation by 1/10 (order 10, fixing ∞)
excludes 1440 and 2880; `T2Row11.table2_row11_full` (336) and `T2Row12.table2_row12_full` (672) on
`X_Δ(147)`, by the order-six element `(1/√3)[[3, −1/7], [21, 0]]`; `T2Row7.table2_row7_full` (`X_Δ(100)`,
240), by an automorphism of order 20 fixing the cusp `−1/10`. Narrowed candidate lists
(`T2Row<r>Cusp.candidates'`): row 22 `[672, 1344]`, rows 23 and 25 `[240, 480, 720, 960, 1440]`,
row 27 `[480, 960, 1440, 1920, 2880]`, by cusp-fixing automorphisms of orders 28 and 10; Table 1 row 12 (`X_Δ(36)`) to
`[36, 72, 108, 144]` (`T1Row12Cusp.candidates'`, order 6 at the cusp `1/6`). Row 22 is complete:
`T2Row22Hstab.table2_row22_full` (`X_Δ(196)`, 672), by the stabilizer of the cusp `1/14`.

Genus-two models without forms: `S26.full_of_relation`, `S29`, `S31`, `S50` give `X0Batch.Full N 2 m`
from any model `y² = F*(x)` with `x` transcendental (the bound `card_fieldAut_le` is unconditional
on the forms).

Generic stabilizer-index exclusion: `StabIndex.card_ne` (any `X_Δ(N)`, a point whose modular
stabilizer is `⟨u⟩`; checked against row 22 by `T2Row22Hstab.card_ne_1344'`).

Narrowed by the stabilizer of `∞` (translation by `1/5`): `T2Row17Inf` … `T2Row20Inf.candidates'`
(rows 17–20 of Table 2 lose 360, 1080, 720, 2160).

Table 1 reductions: `Bases.table1_row15_of_commute`, `Bases.table1_row6_of_normal` (base hypotheses discharged).

General tools: `Branch.card_algEquiv_le` (branch preservation and the bound by twice the Möbius
permutations of the roots), `Lift.ncard_images_le_of_split` (lifting a split reduction),
`Hyper.full_of_model`. -/

#print axioms Paper60.OpusBases.Level40.X0_40_full_aut
#print axioms Paper60.OpusBases.Level40.X0_40_all_modular
#print axioms Paper60.OpusBases.L22.X0_22_full_aut
#print axioms Paper60.OpusBases.L28.X0_28_full_aut
#print axioms Paper60.OpusBases.O30.X0_30_full_aut
#print axioms Paper60.OpusBases.O33.X0_33_full_aut
#print axioms Paper60.OpusBases.O35.X0_35_full_aut
#print axioms Paper60.OpusBases.H23.X0_23_full_aut
#print axioms Paper60.OpusBases.Deck96Conj.fricke_conj_deck
#print axioms Paper60.OpusBases.Deck96Conj.deck96_ne_half
#print axioms Paper60.OpusBases.Deck96Conj.not_normal
#print axioms Paper60.OpusBases.Descent96.over_eq
#print axioms Paper60.OpusBases.Descent96.descends_of_commute
#print axioms Paper60.OpusBases.Descent96.card_centralizer_le
#print axioms Paper60.OpusBases.Sig96.ramificationIdx_mem
#print axioms Paper60.OpusBases.T2Row2.table2_row2_full
#print axioms Paper60.OpusBases.T2Row24.table2_row24_full
#print axioms Paper60.OpusBases.T2Row26.table2_row26_full
#print axioms Paper60.OpusBases.T2Row11.table2_row11_full
#print axioms Paper60.OpusBases.T2Row12.table2_row12_full
#print axioms Paper60.OpusBases.T2Row7.table2_row7_full
#print axioms Paper60.OpusBases.S26.full_of_relation
#print axioms Paper60.OpusBases.S29.full_of_relation
#print axioms Paper60.OpusBases.S31.full_of_relation
#print axioms Paper60.OpusBases.S50.full_of_relation
#print axioms Paper60.OpusBases.T2Row22Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row23Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row25Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row27Cusp.candidates'
#print axioms Paper60.OpusBases.T1Row12Cusp.candidates'
#print axioms Paper60.OpusBases.T2Row22Stab.table2_row22_full_of_stab
#print axioms Paper60.OpusBases.T2Row22Core.fix_eq
#print axioms Paper60.OpusBases.T2Row22Hstab.table2_row22_full
#print axioms Paper60.OpusBases.StabIndex.card_ne
#print axioms Paper60.OpusBases.X96T.orderOf_tAut
#print axioms Paper60.OpusBases.X96T.tAut_x0
#print axioms Paper60.OpusBases.X56T.orderOf_tAut
#print axioms Paper60.OpusBases.X56T.tAut_x0
#print axioms Paper60.OpusBases.X60T.orderOf_tAut
#print axioms Paper60.OpusBases.X60T.tAut_x0
#print axioms Paper60.OpusBases.X120T.orderOf_tAut
#print axioms Paper60.OpusBases.X120T.tAut_x0
#print axioms Paper60.OpusBases.X42W.orderOf_uW
#print axioms Paper60.OpusBases.X42W.uW_fixed
#print axioms Paper60.OpusBases.T2Row17Inf.candidates'
#print axioms Paper60.OpusBases.T2Row18Inf.candidates'
#print axioms Paper60.OpusBases.T2Row19Inf.candidates'
#print axioms Paper60.OpusBases.T2Row20Inf.candidates'
#print axioms Paper60.OpusBases.Bases.table1_row15_of_commute
#print axioms Paper60.OpusBases.Bases.table1_row6_of_normal
#print axioms Paper60.OpusBases.Branch.card_algEquiv_le
#print axioms Paper60.OpusBases.Lift.ncard_images_le_of_split
#print axioms Paper60.OpusBases.Hyper.full_of_model
