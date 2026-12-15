# Table 1, zero-based row 34: level 72, the genus-25 curve

Δ = ⟨−1, 47⟩ = {1, 23, 25, 47, 49, 71} has index four in (ℤ/72)ˣ. X = X_Δ(72) has genus 25 and 96
modular automorphisms. It is a double cover of the genus-nine curve of row 35 (Δ' = ⟨−1, 47, 37⟩),
whose 192 automorphisms are all modular (`Paper60.table1_row35_genus_full_aut`). The cover is
ramified at 16 cusps. The [FLT companion](../../companions/ogg-port/CheckRows72.lean) supplies the Tate realization and proves **full order 96** with every automorphism modular.

The structure follows [row 23](../Row48Hecke/README.md). It reuses its general fibre lemma
`Row48Hecke.exists_deck_of_forget_eq` and the separation lemma `Row48Hecke.Normality.commute_of_separating`.

| File | Results |
|---|---|
| [Genus](Genus.lean) | `genus_H`: X has genus 25. `cusps`: 48 cusps. `cuspGenerator_mem_iff`: the Γ₀(72) cusp generator lies in Γ_Δ(72) unless gcd(72, c) ∈ {2, 4, 6, 12, 18, 36}; its square always does. `cuspFiber_card`: four or two preimages |
| [FormsData](FormsData.lean), [FormsEuler](FormsEuler.lean), [Samples72](Samples72.lean) | The 9 + 16 eta quotients of `level72.py`. Coefficients 0–740 come from packed Euler divisions. The sample and T₃₇ certificates read the packed jets directly |
| [FormsModular](FormsModular.lean) | They are weight-two cusp forms on Γ_Δ(72). The plus forms have characters 1 and (3/·), the minus forms (2/·) and (6/·). δ = ⟨37⟩ acts by +1 and −1 |
| [DimensionX](DimensionX.lean) | `finrank_SX_le : finrank ℂ SX ≤ 25`. The denominator is η₆⁴, with pole divisor A + 3B of degree 24 + 3·8 = 48 = 2g − 2 |
| [Hecke37](Hecke37.lean) | `coeffX_T37X`, `mem_Wp_of_delta`, `mem_Wm_of_delta`, `T37X_plusPiece`, `T37X_minusPiece`. `cubic_of_matrix` transfers a cubic matrix identity on a basis to the operator. `T37X_plus` and `T37X_minus` |
| [Normality](Normality.lean) | General number theory: `not_pow_eq_prime_pow`, `not_isIntegral_root_mod` and `not_pow_eq_pow` for any prime and any quadratics, plus Lucas sequences. `commute_delta_of_commute_frobenius_pow` at 37 and the group version |
| [Cover](Cover.lean) | `deck_eq`: ⟨37⟩ is the only nontrivial automorphism over the base. `descends_of_commute`. `row34_of_commute`: if ⟨37⟩ is central, X has genus 25 and exactly 96 automorphisms, all modular |
| [Assembly](Assembly.lean) | `row34_of_frobenius_realization`, `delta_sq` |

**The two exported Hecke identities**, with the genuine `T37X = heckeH … 37` and `delta = diamondH … ⟨37⟩`
on `SX = SH (gammaDelta 72 Da)`:

```lean
Paper60.Row72Hecke.T37X_plus  : ∀ f : SX, delta f = f → ((T37X - 6) * (T37X + 10) * (T37X - 2)) f = 0
Paper60.Row72Hecke.T37X_minus : ∀ f : SX, delta f = -f → (T37X * (T37X ^ 2 + 64)) f = 0
```

`row34_of_frobenius_realization` has the same shape as the row-23 theorem, with:
- `hq : G ^ 2 - H * G + 37 * δ = 0`;
- `hplus : ∀ x, δ x = x → ((H - 6) * (H + 10) * (H - 2)) x = 0`;
- `hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 64)) x = 0`;
- a nontrivial automorphism `d` over the base with `ρ d = δ`.

It concludes genus 25 and exactly 96 automorphisms, all modular.

**Why 37.** At 11, 13 and 59 the plus and minus spaces share Frobenius powers: either T_p has a
common eigenvalue 0, or two of the quadratics in W = G² have opposite roots. At 37, on the plus
space, W satisfies (W² + 38W + P)(W² − 26W + P)(W² + 70W + P), where P = 37². On the minus space
it satisfies (W − 37)(W² − 10W + P). No positive powers of their roots agree.

[DiamondCompare.realize](../../companions/ogg-port/CheckDiamondRealization.lean) supplies the representation and transfers the cusp identities to the rational Tate module. [The combined theorem](../../companions/ogg-port/CheckTableOneGeometric.lean) includes the arithmetic order.

## Replay

From `lean/`:

```bash
ulimit -s 262144
python3 certificates/row72hecke/level72.py --lean /tmp/S.lean && cmp /tmp/S.lean Paper60/Row72Hecke/Samples72.lean
python3 -B certificates/row72hecke/forms.py   # rewrites FormsData.lean and FormsEuler.lean byte for byte
lake build Paper60.Row72Hecke.Assembly        # FormsEuler alone takes about 20 minutes
for m in Genus FormsData FormsEuler Samples72 FormsModular DimensionX Hecke37 Normality Cover Assembly; do
  lake env leanchecker Paper60.Row72Hecke.$m; done
```

- `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for every endpoint.
- No `sorry`, `admit`, `native_decide`, axioms or `implemented_by`.
