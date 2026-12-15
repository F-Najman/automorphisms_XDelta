# Table 1, zero-based row 23: level 48, the genus-13 curve

Δ = ⟨−1, 25, 47⟩ = {1, 23, 25, 47} has index four in (ℤ/48)ˣ. X = X_Δ(48) has genus 13 and 64 modular
automorphisms. It is a double cover of the genus-five curve of row 24 (Δ' = ⟨−1, 37, 47⟩), whose 96
automorphisms are all modular (`Paper60.table1_row24_genus_full_aut`). The cover is ramified at
eight cusps. The [FLT companion](../../companions/ogg-port/CheckRows48.lean) supplies the Tate realization and proves **full order 64** with every automorphism modular.

| File | Results |
|---|---|
| [Genus](Genus.lean) | `genus_H`: X has genus 13. `cusps`: 40 cusps. `cuspGenerator_mem_iff`: the Γ₀(48) cusp generator lies in Γ_Δ(48) unless gcd(48, c) ∈ {4, 12}. `cuspGenerator_sq_mem`: its square always does. `cuspFiber_card`: four preimages over the eight unramified cusps of X₀(48), two over the four ramified ones |
| [FormsData](FormsData.lean), [FormsEuler](FormsEuler.lean), [Samples48](Samples48.lean) | The 5 + 8 eta quotients of `level48.py`, coefficients 0–104 by packed Euler divisions, and the sample and T₁₃ matrices |
| [FormsModular](FormsModular.lean) | They are weight-two cusp forms on Γ_Δ(48). The plus forms have characters 1 and (3/·), the minus forms (2/·) and (6/·). `delta_plusPiece`, `delta_minusPiece`: δ = ⟨13⟩ acts by +1 and −1 |
| [DimensionX](DimensionX.lean) | `finrank_SX_le : finrank ℂ SX ≤ 13`. The width of Γ_Δ(48) is doubled at the ramified cusps (`normalizedWidth`, via the stabilizer index). The denominator η₂η₄η₆η₁₂ then has order two at 24 cusps and one at the other 16, so the ratios lie in L(D) for a reduced divisor of degree 24 = 2g − 2 |
| [Hecke13](Hecke13.lean) | `coeffX_T13X`: aₙ(T₁₃f) = a₁₃ₙ(f) + 13·[13 ∣ n]·a_{n/13}(δf). `mem_Wp_of_delta`, `mem_Wm_of_delta`: the eigenspaces are the spans of the two families. `T13X_plus` and `T13X_minus` |
| [Normality](Normality.lean) | `commute_delta_of_commute_frobenius_pow`: for commuting G, H, δ over a characteristic-zero field with G² − HG + 13δ = 0, δ² = 1, H = −2 on δ = 1 and H³ + 16H = 0 on δ = −1, every linear map commuting with a positive power of G commutes with δ. `commute_of_frobenius_equivariant` is the group version |
| [Cover](Cover.lean) | `exists_deck_of_forget_eq`: for every inclusion of diamond subgroups, points with the same image differ by a projective diamond (no covering hypothesis). `fibre`, `deck_eq`: ⟨13⟩ is the only nontrivial automorphism over the base. `descends_of_commute`. `row23_of_commute`: if ⟨13⟩ is central, X has genus 13 and exactly 64 automorphisms, all modular |
| [Assembly](Assembly.lean) | `row23_of_frobenius_realization`. `delta_sq`: δ² = 1 on S₂(Γ_Δ(48)). `T13X_add_two` and `T13X_cube`: the cusp-form forms of `hplus` and `hminus` |

**The two exported Hecke identities**, with the genuine `T13X = heckeH … 13` and `delta = diamondH … ⟨13⟩`
on `SX = SH (gammaDelta 48 Da)`:

```lean
Paper60.Row48Hecke.T13X_plus  : ∀ f : SX, delta f = f → T13X f = (-2 : ℂ) • f
Paper60.Row48Hecke.T13X_minus : ∀ f : SX, delta f = -f → T13X (T13X (T13X f)) = (-16 : ℂ) • T13X f
```

The assembly theorem:

```lean
theorem Paper60.Row48Hecke.row23_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 48 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 48 Da) ≃* Aut (gammaDelta 48 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 13 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H + 2 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 16) : Module.End K V) x = 0)
    {d : Aut (gammaDelta 48 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) (hρd : ρ d = δ) :
    Analytic.genus (gammaDelta 48 Da) = 13 ∧ Nat.card (Aut (gammaDelta 48 Da)) = 64 ∧
      ∀ u : Aut (gammaDelta 48 Da), IsModular u
```

Here G is the twisted Frobenius ⟨13⟩·Frob₁₃, as in Codex's `twisted_quadratic`. Since 13 ∈ Δ'∖Δ, ⟨13⟩ is
the deck involution δ itself.

The [Tate realization at 13](../../companions/ogg-port/CheckRows48.lean) supplies all five inputs.
- a faithful ρ;
- the twisted Frobenius G with its equivariance;
- H = T₁₃ and δ = ⟨13⟩ on a rational Tate module;
- the two δ-space identities transferred from `T13X_add_two` and `T13X_cube`;
- the diamond automorphism ⟨13⟩, which is nontrivial and acts by δ.

This specializes [DiamondCompare.realize](../../companions/ogg-port/CheckDiamondRealization.lean) with the nontrivial diamond at 13.

## The separation at 13

Let W = G². Then:
- On δ = 1, W² + 22W + 169 = 0.
- On δ = −1, (W − 13)(W² − 10W + 169) = 0. The χ₈ forms have T₁₃ = ±4i and the χ₂₄ forms have T₁₃ = 0.
- No root t of the first quadratic satisfies t^k = 13^k, since t/13 + 13/t = −22/13.
- No such t satisfies t^k = s^k for a root s of W² − 10W + 169. Otherwise z = t/s would be a root of
  unity, and z + z⁻¹ would be an algebraic integer root of 169X² + 220X − 92. That polynomial is
  linear modulo 13 and has no integer root.

## Replay

From `lean/`:

```bash
ulimit -s 262144
python3 certificates/row48hecke/level48.py --lean /tmp/S.lean && cmp /tmp/S.lean Paper60/Row48Hecke/Samples48.lean
python3 -B certificates/row48hecke/forms.py   # rewrites FormsData.lean and FormsEuler.lean byte for byte
lake build Paper60.Row48Hecke.Assembly
for m in Genus Samples48 FormsData FormsEuler FormsModular DimensionX Hecke13 Normality Cover Assembly; do
  lake env leanchecker Paper60.Row48Hecke.$m; done
```

- `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for every endpoint.
- No `sorry`, `admit`, `native_decide`, axioms or `implemented_by`.

[level48.py](../../certificates/row48hecke/level48.py) and [forms.py](../../certificates/row48hecke/forms.py) are
new. Python only generates data; Lean checks every claim.
