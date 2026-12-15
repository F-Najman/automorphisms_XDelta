# Table 1, zero-based rows 21 and 22: the two genus-7 double covers of X₀(48)

| Row | Δ | Kernel of | Prime | T_p on δ = 1 | T_p on δ = −1 |
|---|---|---|---|---|---|
| 21 | ⟨−1, 19, 47⟩ = {1, 5, 19, 23, 25, 29, 43, 47} | (6/·) | 5 | −2 | 0 |
| 22 | ⟨−1, 25, 17, 31⟩ = {1, 7, 17, 23, 25, 31, 41, 47} | (2/·) | 7 | 0 | −2 |

Both curves X = X_Δ(48) have genus 7 and 32 modular automorphisms. Each is a double cover of X₀(48),
ramified at the four cusps over gcd(48, c) ∈ {4, 12}. Every automorphism of X₀(48) is modular:
`Paper60.X0Aut.X0_48_full_aut`, in [X0Aut](../X0Aut/README.md). The [FLT companion](../../companions/ogg-port/CheckRows48.lean) supplies the Tate realization and proves **full order 32** on each curve.

The structure follows [row 23](../Row48Hecke/README.md) and [row 34](../Row72Hecke/README.md).
This directory holds row 21 and the shared separation lemma; [Table1Row22](../Table1Row22) has the same files
for row 22.

| File | Results |
|---|---|
| [Genus](Genus.lean) | `genus_H`: genus 7. `cusps`: 20 cusps. `cuspGenerator_mem_iff`: the Γ₀(48) cusp generator lies in Γ_Δ(48) unless gcd(48, c) ∈ {4, 12}; its square always does |
| [FormsData](FormsData.lean), [FormsEuler](FormsEuler.lean), [Samples](Samples.lean) | The three plus forms (Γ₀(48)) and the four minus forms (character (6/·) for row 21, (2/·) for row 22) of `certificates/row48b/level48b.py`. Coefficients come from packed Euler divisions. `hecke_samples`: T_p is the scalar on the sample coefficients |
| [FormsModular](FormsModular.lean) | They are weight-two cusp forms on Γ_Δ(48), and δ = ⟨13⟩ acts by +1 and −1 |
| [DimensionX](DimensionX.lean) | `finrank_SX_le : finrank ℂ SX ≤ 7`. The denominator η₂η₄η₆η₁₂ has a pole divisor of degree 12 = 2g − 2 |
| [Hecke](Hecke.lean) | `diamond_p`: ⟨p⟩ = 1 on SX, since p ∈ Δ. `mem_Wp_of_delta` and `mem_Wm_of_delta`. `T5X_plus` and `T5X_minus` (row 22: `T7X_plus`, `T7X_minus`) |
| [Normality](Normality.lean) | `commute_of_scalar_side`, for H = 0 on one eigenspace of ε and H = c on the other, with p ∤ c². Group version `commute_of_frobenius_equivariant`. Used by both rows |
| [Cover](Cover.lean) | `deck_eq`: ⟨13⟩ is the only nontrivial automorphism over X₀(48). `descends_of_commute`. `row21_of_commute`: if ⟨13⟩ is central, then X has genus 7 and exactly 32 automorphisms, all modular |
| [Assembly](Assembly.lean) | `row21_of_frobenius_realization`, `delta_sq` |

**The exported Hecke identities**, with the genuine `T5X = heckeH … 5` (row 22: `T7X`) and
`delta = diamondH … ⟨13⟩` on `SX = SH (gammaDelta 48 Da)`:

```lean
Paper60.Table1Row21.T5X_plus  : ∀ f : SX, delta f = f → T5X f = (-2 : ℂ) • f
Paper60.Table1Row21.T5X_minus : ∀ f : SX, delta f = -f → T5X f = (0 : ℂ) • f
Paper60.Table1Row22.T7X_plus  : ∀ f : SX, delta f = f → T7X f = (0 : ℂ) • f
Paper60.Table1Row22.T7X_minus : ∀ f : SX, delta f = -f → T7X f = (-2 : ℂ) • f
```

**The realization hypotheses.** `row21_of_frobenius_realization` has the shape of the row-23 and
row-34 theorems. Since p ∈ Δ, ⟨p⟩ = 1 and G is Frobenius itself:
- `hq : G ^ 2 - H * G + 5 = 0`;
- `hplus : ∀ x, δ x = x → (H + 2) x = 0`;
- `hminus : ∀ x, δ x = -x → H x = 0`;
- a nontrivial automorphism `d` over X₀(48) with `ρ d = δ`.

`row22_of_frobenius_realization` uses 7, `H x = 0` on δ = 1 and `(H + 2) x = 0` on δ = −1. Both
conclude genus 7 and exactly 32 automorphisms, all modular.

**Why separation works.** Where H = 0, G² = −p. Where H = c, W = G² satisfies
W² − (c² − 2p)W + p² = 0. If a root t had t^k = (−p)^k, then −t/p would be a root of unity whose
trace −(c² − 2p)/p is an algebraic integer, so p ∣ c². Here c = −2 and p ∈ {5, 7}.

[DiamondCompare.realize](../../companions/ogg-port/CheckDiamondRealization.lean) supplies the representation and transfers the cusp identities to the rational Tate module. [The combined theorem](../../companions/ogg-port/CheckTableOneGeometric.lean) includes the arithmetic order.

## Replay

From `lean/`:

```bash
ulimit -s 262144
python3 -B certificates/row48b/level48b.py 21   # rewrites Table1Row21/{FormsData,FormsEuler,Samples}.lean byte for byte
python3 -B certificates/row48b/level48b.py 22
lake build Paper60.Table1Row21.Assembly Paper60.Table1Row22.Assembly
for m in Genus FormsData FormsEuler Samples FormsModular DimensionX Hecke Normality Cover Assembly; do
  lake env leanchecker Paper60.Table1Row21.$m; done
for m in Genus FormsData FormsEuler Samples FormsModular DimensionX Hecke Cover Assembly; do
  lake env leanchecker Paper60.Table1Row22.$m; done
```

- `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for every endpoint.
- No `sorry`, `admit`, `native_decide`, axioms or `implemented_by`.
