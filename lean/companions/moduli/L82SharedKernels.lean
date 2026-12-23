import L82SharedModular

/-! # Lemma 8.2(b) through two Hecke-kernel cuts: user-facing form

Worker 3, Paper 60. This module is added after the review freeze and does not modify the
frozen modules `L82Shared … L82SharedModular`.

**Whole-CM operator vs per-field cuts.** Nothing here uses the library's `CMOperator`, which
cuts out the whole CM part for all CM fields at once. The per-field CM parts are the Hecke-kernel
cuts `ker T_{p₁}` and `ker T_{p₂}`. Each is the image of an integral Hecke polynomial `P_i`
(`m_i` times the projector onto `ker T_{p_i}`). It is central among geometric endomorphisms
because Frobenius at `p_i` separates it.

**Criterion (paper language).** Let `Δ ⊂ Δ'` have index 2 with `-1 ∈ Δ`. Suppose there are
good odd primes `p₁, p₂` such that:
* `ker T_{p₁}` contains every shared isotypic component. Here it is the part with CM by the
  shared field `F`, and `p₁` is inert in `F`.
* `ker T_{p₂}` lies in `A`. Here it is the part with CM by the other field `F'`.
* Everything outside `ker T_{p₁} + ker T_{p₂}` lies in `J^H`.
* On the complement of `ker T_{p_i}`, `T_{p_i}² − 2p_i⟨p_i⟩` takes only values `−a` with
  `p_i ∤ a`. Then no eigenvalue of `Frob²` on that complement has a power equal to a power of
  `p_i`.

Then `2 dim S ≤ 2 dim ker T_{p₁} < g − 1` gives `SmallShared`. Every hypothesis is an identity of
Hecke operators on `S₂(Γ_Δ(N))`, or a rank bound there (`smallShared_of_hecke_kernels`).

For `N = 128` and `N = 144` this gives `Cusp128min` and `Cusp144min`: eight identities and one
rank bound each. They imply the frozen `Cusp128` and `Cusp144`, because the two identities
`P² = mP` follow from `T_p P = 0` by polynomial algebra. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open Polynomial
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.CMComparison Paper60.SectionThree Paper60.Forget Paper60.Forget.Blocks Paper60.Descent
open Paper60.OggHecke Paper60.OggHecke.TateComparison Paper60.NearHurwitzWork

local notation "Qb" => AlgebraicClosure ℚ

section General
variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "E" => cuspHeckeEval N Δ ∅

/-- If `P - m = T_p · Q` as polynomials and `T_p P = 0` on cusp forms, then `P² = m P` on cusp
forms. -/
theorem sq_cusp_of_kernel {p : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N) {P Q : PolynomialAt N} {m : ℤ}
    (hQ : P - MvPolynomial.C m = tVar N hp hN * Q) (h2 : E (tVar N hp hN * P) = 0) :
    E (P * P - MvPolynomial.C m * P) = 0 := by
  have : P * P - MvPolynomial.C m * P = (tVar N hp hN * P) * Q := by
    have e : P * P - MvPolynomial.C m * P = P * (P - MvPolynomial.C m) := by ring
    rw [e, hQ]
    ring
  rw [this, map_mul, h2, zero_mul]

/-- **Lemma 8.2(b) hypothesis from two Hecke-kernel cuts** (identities on cusp forms). -/
theorem smallShared_of_hecke_kernels (R : RationalCurve N Δ κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hc : Δ.relIndex Δ' = 2)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hN₁ : ¬ p₁ ∣ N) (hN₂ : ¬ p₂ ∣ N)
    (hodd₁ : p₁ ≠ 2) (hodd₂ : p₂ ≠ 2)
    {P₁ P₂ Q₁ Q₂ : PolynomialAt N} {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hQ₁ : P₁ - MvPolynomial.C m₁ = tVar N hp₁ hN₁ * Q₁)
    (hQ₂ : P₂ - MvPolynomial.C m₂ = tVar N hp₂ hN₂ * Q₂)
    {as₁ as₂ : List ℤ} (has₁ : ∀ a ∈ as₁, ¬ (p₁ : ℤ) ∣ a) (has₂ : ∀ a ∈ as₂, ¬ (p₂ : ℤ) ∣ a)
    {e₀ : (ZMod N)ˣ} (he₀ : e₀ ∈ Δ') (hne : e₀ ∉ Δ)
    (k₁ : E (dVar N hp₁ hN₁ ^ 2 - 1) = 0) (k₂ : E (tVar N hp₁ hN₁ * P₁) = 0)
    (k₃ : E ((as₁.map (plusFactor N hp₁ hN₁)).prod * (MvPolynomial.C m₁ - P₁)) = 0)
    (l₁ : E (dVar N hp₂ hN₂ ^ 2 - 1) = 0) (l₂ : E (tVar N hp₂ hN₂ * P₂) = 0)
    (l₃ : E ((as₂.map (plusFactor N hp₂ hN₂)).prod * (MvPolynomial.C m₂ - P₂)) = 0)
    (hW : E ((1 + MvPolynomial.X (.inr e₀)) * P₂) = 0)
    (hnon : E ((1 - MvPolynomial.X (.inr e₀)) *
      ((MvPolynomial.C m₁ - P₁) * (MvPolynomial.C m₂ - P₂))) = 0)
    {k : ℕ} (hrank : Module.finrank ℂ (LinearMap.range (E P₁)) ≤ k)
    (hg : 2 * k < genusFF Qb (B Δ) - 1) : SmallShared R Δ' := by
  obtain ⟨w₁, hw₁⟩ := exists_evaluation Δ P₁
  obtain ⟨w₂, hw₂⟩ := exists_evaluation Δ P₂
  have hcard : Nat.card (Deck.group N Δ Δ') = 2 := (Deck.card_group hs).trans hc
  refine smallShared_of_heckeSplit R
    (heckeSplit_of_quad hm₁ hm₂ hw₁ hw₂
      (sq_of_cusp hw₁ m₁ (sq_cusp_of_kernel hp₁ hN₁ hQ₁ k₂))
      (sq_of_cusp hw₂ m₂ (sq_cusp_of_kernel hp₂ hN₂ hQ₂ l₂))
      hp₁.pos hp₂.pos has₁ has₂
      (quadSeparates_of_cusp hp₁ hN₁ hodd₁ hw₁ hm₁ as₁ k₁ k₂ k₃)
      (quadSeparates_of_cusp hp₂ hN₂ hodd₂ hw₂ hm₂ as₂ l₁ l₂ l₃)
      (norm_mul_of_cusp hs hcard he₀ hne hw₂ hW)
      (complement_mul_of_cusp hs hcard he₀ hne hw₁ hw₂ m₁ m₂ hnon)
      (by rw [tate_rank_eq hw₁]; omega)) hg

/-- **Lemma 8.2(b), descent form**, from two Hecke-kernel cuts. -/
theorem descent_of_hecke_kernels (h : Δ < Δ') (R : RationalCurve N Δ κ)
    (S : RationalCurve N Δ' κ) (ι : Qb →ₐ[ℚ] ℂ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hc : Δ.relIndex Δ' = 2) (hg' : 2 ≤ genusFF Qb (B Δ'))
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hN₁ : ¬ p₁ ∣ N) (hN₂ : ¬ p₂ ∣ N)
    (hodd₁ : p₁ ≠ 2) (hodd₂ : p₂ ≠ 2)
    {P₁ P₂ Q₁ Q₂ : PolynomialAt N} {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hQ₁ : P₁ - MvPolynomial.C m₁ = tVar N hp₁ hN₁ * Q₁)
    (hQ₂ : P₂ - MvPolynomial.C m₂ = tVar N hp₂ hN₂ * Q₂)
    {as₁ as₂ : List ℤ} (has₁ : ∀ a ∈ as₁, ¬ (p₁ : ℤ) ∣ a) (has₂ : ∀ a ∈ as₂, ¬ (p₂ : ℤ) ∣ a)
    {e₀ : (ZMod N)ˣ} (he₀ : e₀ ∈ Δ') (hne : e₀ ∉ Δ)
    (k₁ : E (dVar N hp₁ hN₁ ^ 2 - 1) = 0) (k₂ : E (tVar N hp₁ hN₁ * P₁) = 0)
    (k₃ : E ((as₁.map (plusFactor N hp₁ hN₁)).prod * (MvPolynomial.C m₁ - P₁)) = 0)
    (l₁ : E (dVar N hp₂ hN₂ ^ 2 - 1) = 0) (l₂ : E (tVar N hp₂ hN₂ * P₂) = 0)
    (l₃ : E ((as₂.map (plusFactor N hp₂ hN₂)).prod * (MvPolynomial.C m₂ - P₂)) = 0)
    (hW : E ((1 + MvPolynomial.X (.inr e₀)) * P₂) = 0)
    (hnon : E ((1 - MvPolynomial.X (.inr e₀)) *
      ((MvPolynomial.C m₁ - P₁) * (MvPolynomial.C m₂ - P₂))) = 0)
    {k : ℕ} (hrank : Module.finrank ℂ (LinearMap.range (E P₁)) ≤ k)
    (hg : 2 * k < genusFF Qb (B Δ) - 1) : DescentConclusion h.le R S ι :=
  lemma82b h R S hs ι hg' hc
    (smallShared_of_hecke_kernels R hs hc hp₁ hp₂ hN₁ hN₂ hodd₁ hodd₂ hm₁ hm₂ hQ₁ hQ₂ has₁ has₂
      he₀ hne k₁ k₂ k₃ l₁ l₂ l₃ hW hnon hrank hg)

end General

/-! ### N = 128 and N = 144 with the minimal premises -/

section Levels
local notation "E128" => cuspHeckeEval 128 L128.D128 ∅
local notation "E144" => cuspHeckeEval 144 L144.D144 ∅

theorem sq128a : P128a - MvPolynomial.C (-128) =
    tVar 128 p3 n3 * (tVar 128 p3 n3 * (tVar 128 p3 n3 ^ 4 + 8 * tVar 128 p3 n3 ^ 2 - 16)) := by
  simp only [P128a, map_neg, map_ofNat]
  ring

theorem sq128b : P128b - MvPolynomial.C (-64) =
    tVar 128 p5 n5 * (tVar 128 p5 n5 * (tVar 128 p5 n5 ^ 2 + 12)) := by
  simp only [P128b, map_neg, map_ofNat]
  ring

theorem sq144a : P144a - MvPolynomial.C (-144) =
    tVar 144 p5 n5' * (tVar 144 p5 n5' * (tVar 144 p5 n5' ^ 4 + 16 * tVar 144 p5 n5' ^ 2 - 44)) := by
  simp only [P144a, map_neg, map_ofNat]
  ring

theorem sq144b : P144b - MvPolynomial.C 12288 =
    tVar 144 p19 n19 * (tVar 144 p19 n19 * (tVar 144 p19 n19 ^ 4 - 68 * tVar 144 p19 n19 ^ 2 + 64)) := by
  simp only [P144b, map_ofNat]
  ring

/-- **Minimal remaining hypotheses at N = 128** (`Δ = ⟨-1, 25, 127⟩`). There are eight identities
of Hecke operators on `S₂(Γ_Δ(128))`, with `T_p = tVar`, `⟨p⟩ = dVar`,
`P128a = (T₃²-4)(T₃²+4)(T₃²+8)` and `P128b = (T₅²-4)(T₅²+16)`:
1. `⟨3⟩² = 1`
2. `T₃ P128a = 0`
3. `(T₃²-6⟨3⟩+2)(T₃²-6⟨3⟩-2)(-128-P128a) = 0`
4. `⟨5⟩² = 1`
5. `T₅ P128b = 0`
6. `(T₅²-10⟨5⟩+6)(-64-P128b) = 0`
7. `(1+⟨5⟩) P128b = 0`
8. `(1-⟨5⟩)(-128-P128a)(-64-P128b) = 0`

There is also one rank bound: `rank P128a ≤ 7`. Magma verifies all of them exactly
(w3/magma/verify_identities.log). -/
def Cusp128min : Prop :=
  E128 (dVar 128 p3 n3 ^ 2 - 1) = 0 ∧
  E128 (tVar 128 p3 n3 * P128a) = 0 ∧
  E128 (([2, -2].map (plusFactor 128 p3 n3)).prod * (MvPolynomial.C (-128) - P128a)) = 0 ∧
  E128 (dVar 128 p5 n5 ^ 2 - 1) = 0 ∧
  E128 (tVar 128 p5 n5 * P128b) = 0 ∧
  E128 (([6].map (plusFactor 128 p5 n5)).prod * (MvPolynomial.C (-64) - P128b)) = 0 ∧
  E128 ((1 + dVar 128 p5 n5) * P128b) = 0 ∧
  E128 ((1 - dVar 128 p5 n5) *
    ((MvPolynomial.C (-128) - P128a) * (MvPolynomial.C (-64) - P128b))) = 0 ∧
  Module.finrank ℂ (LinearMap.range (E128 P128a)) ≤ 7

/-- **Minimal remaining hypotheses at N = 144** (`Δ = ⟨-1, 11, 71⟩`). These are as for
`Cusp128min`, with `T₅` and `P144a = (T₅²-4)(T₅²+2)(T₅²+18)` (`m = -144`, `as = [6,-8,8]`), with `T₁₉`
and `P144b = (T₁₉²-16)(T₁₉²-64)(T₁₉²+12)` (`m = 12288`, `as = [22,-26]`), with `⟨5⟩` in the norm
and complement identities, and with `rank P144a ≤ 8`. -/
def Cusp144min : Prop :=
  E144 (dVar 144 p5 n5' ^ 2 - 1) = 0 ∧
  E144 (tVar 144 p5 n5' * P144a) = 0 ∧
  E144 (([6, -8, 8].map (plusFactor 144 p5 n5')).prod * (MvPolynomial.C (-144) - P144a)) = 0 ∧
  E144 (dVar 144 p19 n19 ^ 2 - 1) = 0 ∧
  E144 (tVar 144 p19 n19 * P144b) = 0 ∧
  E144 (([22, -26].map (plusFactor 144 p19 n19)).prod * (MvPolynomial.C 12288 - P144b)) = 0 ∧
  E144 ((1 + dVar 144 p5 n5') * P144b) = 0 ∧
  E144 ((1 - dVar 144 p5 n5') *
    ((MvPolynomial.C (-144) - P144a) * (MvPolynomial.C 12288 - P144b))) = 0 ∧
  Module.finrank ℂ (LinearMap.range (E144 P144a)) ≤ 8

theorem cusp128_of_min (h : Cusp128min) : Cusp128 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, hk⟩ := h
  exact ⟨a1, a2, a3, sq_cusp_of_kernel p3 n3 sq128a a2, b1, b2, b3,
    sq_cusp_of_kernel p5 n5 sq128b b2, c1, c2, hk⟩

theorem cusp144_of_min (h : Cusp144min) : Cusp144 := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, hk⟩ := h
  exact ⟨a1, a2, a3, sq_cusp_of_kernel p5 n5' sq144a a2, b1, b2, b3,
    sq_cusp_of_kernel p19 n19 sq144b b2, c1, c2, hk⟩

/-- **Row 39 (N = 128)**: the Lemma 8.2 conclusion, conditional on `Cusp128min`. -/
theorem descent_128_of_min {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : Cusp128min) : DescentConclusion D128_lt_top.le R S ι :=
  descent_128_of_cusp R S ι (cusp128_of_min h)

/-- **Row 40 (N = 144)**: the Lemma 8.2 conclusion, conditional on `Cusp144min`. -/
theorem descent_144_of_min {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) (S : RationalCurve 144 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : Cusp144min) : DescentConclusion D144_lt_top.le R S ι :=
  descent_144_of_cusp R S ι (cusp144_of_min h)

/-- **Row 39 (N = 128)**: all automorphisms are modular, conditional on `Cusp128min`. -/
theorem modular_128_of_min (κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 128 L128.D128 κ) (ι : Qb →ₐ[ℚ] ℂ) (h : Cusp128min) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  modular_128_of_cusp κ R ι (cusp128_of_min h)

/-- **Row 40 (N = 144)**: all automorphisms are modular, conditional on `Cusp144min`. -/
theorem modular_144_of_min (κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 144 L144.D144 κ) (ι : Qb →ₐ[ℚ] ℂ) (h : Cusp144min) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  modular_144_of_cusp κ R ι (cusp144_of_min h)

end Levels

#print axioms smallShared_of_hecke_kernels
#print axioms descent_of_hecke_kernels
#print axioms cusp128_of_min
#print axioms cusp144_of_min
#print axioms descent_128_of_min
#print axioms descent_144_of_min
#print axioms modular_128_of_min
#print axioms modular_144_of_min

end Paper60.Lemma82
