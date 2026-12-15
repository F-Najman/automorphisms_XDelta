# Table 1, zero-based row 37: level 96, the genus-17 curve

Δ = ⟨−1, 43, 95⟩ is the set of units with (24/d) = 1. X = X_Δ(96) has genus 17 and 128 modular
automorphisms (`NearHurwitzWork.L96`). **Row 37 is not complete.** All results here are either
unconditional statements about cusp forms and covers, or conditional theorems whose hypotheses are
stated.

| File | Results |
|---|---|
| [Cover](Cover.lean) | `base_genus`: X₀(96) has genus 9. `cover`: X → X₀(96) has degree 2 and is unramified. `card_deckGroup = 2`, `deck_modular`. `seven_not_mem_Da_five_mem_Da`: ⟨7⟩ is the nontrivial coset and 5 ∈ Δ. `row37_of_normal (hnormal) (hbase)`: if the deck group is normal and every automorphism of X₀(96) is modular, then X has exactly 128 automorphisms, all modular |
| [Normality](Normality.lean) | `commute_delta_of_commute_frobenius_pow`: for commuting F, H, δ over a characteristic-zero field with F² − HF + 5 = 0, δ² = 1, H² = 4 on δ = 1 and H = 0 on δ = −1, every linear map commuting with a positive power of F commutes with δ. `commute_of_frobenius_equivariant` is the group version |
| [Samples96](Samples96.lean) | Codex's finite certificates, unchanged: sample inverses and the T₅ matrices on the sample coefficients |
| [FormsData](FormsData.lean), [FormsEuler](FormsEuler.lean) | The 9 + 8 eta quotients of `level96.py`. Their coefficients 0–55 are certified by packed Euler divisions and agree with `Samples96` |
| [FormsModular](FormsModular.lean) | They are weight-two cusp forms on Γ_Δ(96), with nebentypus trivial on Δ (`plusPiece`, `minusPiece`). `delta_plusPiece` and `delta_minusPiece`: ⟨7⟩ acts by +1 and −1 |
| [DimensionX](DimensionX.lean) | `finrank_SX_le : finrank ℂ SX ≤ 17`. The denominator η₄η₈η₁₂η₂₄ has order exactly 2 at all twelve cusp denominators (`denomX_order`, checked by the kernel), so the ratios have at most simple poles at the 32 cusps; Clifford's theorem then gives the bound |
| [Hecke5](Hecke5.lean) | `diamond_five`: ⟨5⟩ = 1 on S₂(Γ_Δ(96)). `coeffX_T5X`: aₙ(T₅f) = a₅ₙ(f) + 5·[5 ∣ n]·a_{n/5}(f). `mem_Wp_of_delta` and `mem_Wm_of_delta`: the eigenspaces are the spans of the two families. `T5X_plus` and `T5X_minus` |
| [Assembly](Assembly.lean) | `row37_of_frobenius_realization`: the Frobenius hypotheses at 5 plus `hbase` give the full count. `T5X_sq_sub_four`: the cusp-form form of `hplus` |

**The two exported Hecke identities**, with the genuine `T5X = heckeH … 5` and `delta = diamondH … ⟨7⟩` on
`SX = SH (gammaDelta 96 Da)`:

```lean
Paper60.Row96Hecke.T5X_plus  : ∀ f : SX, delta f = f → T5X (T5X f) = (4 : ℂ) • f
Paper60.Row96Hecke.T5X_minus : ∀ f : SX, delta f = -f → T5X f = 0
```

**Remaining inputs, not proved here:**
- The Tate-module realization at 5: a faithful ρ, a Frobenius F with equivariance, H and δ satisfying
  the hypotheses of `row37_of_frobenius_realization`, with the two δ-space identities transferred
  from `T5X_plus` and `T5X_minus`.
- `hbase`: every automorphism of X₀(96) is modular.

## Replay

From `lean/`:

```bash
ulimit -s 262144
python3 certificates/row96hecke/level96.py --lean /tmp/S.lean && cmp /tmp/S.lean Paper60/Row96Hecke/Samples96.lean
python3 -B certificates/row96hecke/forms.py   # rewrites FormsData.lean and FormsEuler.lean byte for byte
lake build Paper60.Row96Hecke.Assembly
for m in Samples96 FormsData FormsEuler Cover FormsModular DimensionX Hecke5 Normality Assembly; do
  lake env leanchecker Paper60.Row96Hecke.$m; done
```

- `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for every endpoint
  ([axioms.log](../../certificates/row96hecke/axioms.log)).
- `leanchecker` passes on all nine modules ([leanchecker.log](../../certificates/row96hecke/leanchecker.log)).
- No `sorry`, `admit`, `native_decide`, axioms or `implemented_by`.

[level96.py](../../certificates/row96hecke/level96.py) and [Samples96](Samples96.lean) are Codex's packet
files, copied unchanged. [forms.py](../../certificates/row96hecke/forms.py) is new.
