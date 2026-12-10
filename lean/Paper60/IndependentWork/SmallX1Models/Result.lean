import Paper60.IndependentWork.SmallGenus.Result
import Paper60.IndependentWork.GenusEnumeration.Result
import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups

/-! # Small X₁ models, stage `SmallX1Models` (parent P12): `X₁(13)` first

This module proves partial steps. It does **not** prove the requested model comparison or
automorphism upper bound, so it deliberately exposes no endpoint named `result`.

Actual analytic curves (`Paper60.Analytic.Curve`):

* `genus_Gamma1_13`: `g(X₁(13)) = 2`.
* `delta5`: the subgroup `{±1, ±5} ≤ (ℤ/13)ˣ`, given as a checked mask with residues
  `[1, 5, 8, 12]` (`bitsL_delta5`).
* `genus_gammaDelta_13_delta5`: `g(X_{±1,±5}(13)) = 0`.
* `gamma1_13_le_delta5`: `Γ₁(13) ≤ Γ_{±1,±5}(13)`.
* `index_delta5`: `[(ℤ/13)ˣ : {±1,±5}] = 3`.

Published model `y² = f₁₃(x)` with `f₁₃ = x⁶ - 2x⁵ + x⁴ - 2x³ + 6x² - 4x + 1`, stated purely
algebraically and not compared with the actual curve:

* `f13_sigma_poly` and `f13_sigma`: `(1-x)⁶ f₁₃(1/(1-x)) = f₁₃(x)`.
* `sigma`: the automorphism `(x, y) ↦ (1/(1-x), y/(1-x)³)` of the affine model points with
  `x ∉ {0, 1}`.
* `sigma_cube`: `σ³ = ι`, where `ι : (x, y) ↦ (x, -y)` is the hyperelliptic involution.
  So `σ` has order 6, the order of the diamond group `(ℤ/13)ˣ/±1`.
* `f13_bezout`: `A·f₁₃ + B·f₁₃' = 104`, giving `f13_no_double_root`, `f13Poly_separable` and
  `f13Poly_squarefree` over any field where `104 ≠ 0`, i.e. characteristic not `2` or `13`.

Group theory of the cover `X₁(13) → X_{±1,±5}(13)`:

* `projectiveIndex_Gamma1_13 = 84`, `projectiveIndex_gammaDelta_13_delta5 = 42`.
* `relIndex_adjoinNegOne_Gamma1_13`: `[Γ_{±1,±5}(13) : ±Γ₁(13)] = 2`.
-/

namespace Paper60.IndependentWork.SmallX1Models

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open Paper60.IndependentWork.GenusEnumeration
open scoped MatrixGroups

/-! ## The actual curves -/

theorem gamma0_index_13 : (Gamma0 13).index = 14 := Gamma0_prime_index 13 (by norm_num)

/-- **Genus of the actual curve `X₁(13)` is two.** -/
theorem genus_Gamma1_13 : Analytic.genus (Gamma1 13) = 2 := by
  have h := SmallGenus.genus_Gamma1_eq 13 (by norm_num)
  rw [gamma0_index_13, show ∑ d ∈ Nat.divisors 13, Nat.totient d * Nat.totient (13 / d) = 24 by
    decide, show Nat.totient 13 = 12 by decide] at h
  omega

/-- Bit mask of `{1, 5, 8, 12} = {±1, ±5} ⊆ ZMod 13`. -/
def delta5Mask : ℕ := 4386

theorem bitsL_delta5 : bitsL 13 delta5Mask = [1, 5, 8, 12] := by decide

theorem validB_delta5 : validB 13 delta5Mask = true := by decide

/-- The subgroup `{±1, ±5}` of `(ℤ/13ℤ)ˣ`. -/
def delta5 : Subgroup (ZMod 13)ˣ := maskSub delta5Mask validB_delta5

theorem index_delta5 : delta5.index = 3 := by
  rw [delta5, index_maskSub]; decide

/-- `Γ₁(13) ≤ Γ_{±1,±5}(13)`, so `X₁(13)` covers `X_{±1,±5}(13)`. -/
theorem gamma1_13_le_delta5 : Gamma1 13 ≤ gammaDelta 13 delta5 :=
  gamma1_le_gammaDelta 13 delta5

/-- **The actual quotient curve `X_{±1,±5}(13)` has genus zero.** -/
theorem genus_gammaDelta_13_delta5 : Analytic.genus (gammaDelta 13 delta5) = 0 := by
  have h := twelve_mul_genus_maskSub (N := 13) delta5Mask validB_delta5
  have h1 : e2B 13 delta5Mask * (Nat.totient 13 / sizeB 13 delta5Mask) = 6 := by decide
  have h2 : e3B 13 delta5Mask * (Nat.totient 13 / sizeB 13 delta5Mask) = 0 := by decide
  have h3 : cuspB 13 delta5Mask (sizeB 13 delta5Mask) = 6 := by decide
  have h4 : psiB 13 * (Nat.totient 13 / sizeB 13 delta5Mask) = 42 := by decide
  rw [h1, h2, h3, h4] at h
  show Analytic.genus (gammaDelta 13 (maskSub delta5Mask validB_delta5)) = 0
  omega

/-! ## The published hyperelliptic model (pure algebra, no comparison) -/

/-- `f₁₃(x) = x⁶ - 2x⁵ + x⁴ - 2x³ + 6x² - 4x + 1`. -/
def f13 {K : Type*} [CommRing K] (x : K) : K :=
  x ^ 6 - 2 * x ^ 5 + x ^ 4 - 2 * x ^ 3 + 6 * x ^ 2 - 4 * x + 1

/-- Homogenised form of the invariance under `x ↦ 1/(1-x)`. -/
theorem f13_sigma_poly {K : Type*} [CommRing K] (x : K) :
    1 - 2 * (1 - x) + (1 - x) ^ 2 - 2 * (1 - x) ^ 3 + 6 * (1 - x) ^ 4 - 4 * (1 - x) ^ 5 +
      (1 - x) ^ 6 = f13 x := by
  unfold f13; ring

theorem f13_sigma {K : Type*} [Field K] (x : K) (hx : x ≠ 1) :
    (1 - x) ^ 6 * f13 (1 / (1 - x)) = f13 x := by
  have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [← f13_sigma_poly]; unfold f13; field_simp; ring

/-- Affine points of the model with `x ∉ {0, 1}`. -/
def ModelPt (K : Type*) [Field K] : Type _ :=
  {p : K × K // p.2 ^ 2 = f13 p.1 ∧ p.1 ≠ 0 ∧ p.1 ≠ 1}

/-- The order-six automorphism `(x, y) ↦ (1/(1-x), y/(1-x)³)`. -/
def sigma {K : Type*} [Field K] (p : ModelPt K) : ModelPt K := by
  refine ⟨(1 / (1 - p.1.1), p.1.2 / (1 - p.1.1) ^ 3), ?_, ?_, ?_⟩
  · obtain ⟨⟨x, y⟩, hy, -, h1⟩ := p
    have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have := f13_sigma x h1
    simp only at hy ⊢
    rw [div_pow, ← pow_mul, hy, ← this]
    field_simp
    ring
  · obtain ⟨⟨x, y⟩, -, -, h1⟩ := p
    have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    simpa using h
  · obtain ⟨⟨x, y⟩, -, h0, h1⟩ := p
    have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    simp only
    intro he
    rw [div_eq_one_iff_eq h] at he
    exact h0 (by linear_combination he)

/-- The hyperelliptic involution `(x, y) ↦ (x, -y)`. -/
def iota {K : Type*} [Field K] (p : ModelPt K) : ModelPt K :=
  ⟨(p.1.1, -p.1.2), by simpa [neg_sq] using p.2.1, p.2.2⟩

theorem iota_iota {K : Type*} [Field K] (p : ModelPt K) : iota (iota p) = p := by
  apply Subtype.ext; simp [iota]

/-- **`σ³ = ι`.** Hence `σ⁶ = id` and `σ` has order six. -/
theorem sigma_cube {K : Type*} [Field K] (p : ModelPt K) :
    sigma (sigma (sigma p)) = iota p := by
  obtain ⟨⟨x, y⟩, hy, h0, h1⟩ := p
  simp only at h0 h1
  have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  apply Subtype.ext
  simp only [sigma, iota, Prod.mk.injEq]
  have hx' : (1 - 1 / (1 - x)) = -x / (1 - x) := by field_simp; ring
  have hx'' : 1 - (1 - x) / -x = 1 / x := by field_simp; ring
  rw [hx', one_div_div, hx'']
  constructor
  · field_simp
  · field_simp

theorem sigma_six {K : Type*} [Field K] (p : ModelPt K) :
    sigma (sigma (sigma (sigma (sigma (sigma p))))) = p := by
  rw [sigma_cube, sigma_cube, iota_iota]

/-! ## Separability of the model sextic (pure algebra)

An explicit Bézout certificate `A·f₁₃ + B·f₁₃' = 104 = 2³·13`. It was computed by an extended
Euclidean algorithm over `ℚ` and the content `2·41²` was cleared. Lean checks it by `ring`. -/

/-- `f₁₃'(x) = 6x⁵ - 10x⁴ + 4x³ - 6x² + 12x - 4`. -/
def f13' {K : Type*} [CommRing K] (x : K) : K :=
  6 * x ^ 5 - 10 * x ^ 4 + 4 * x ^ 3 - 6 * x ^ 2 + 12 * x - 4

/-- Bézout cofactor of `f₁₃`. -/
def bezA {K : Type*} [CommRing K] (x : K) : K :=
  548 - 252 * x + 54 * x ^ 2 - 416 * x ^ 3 + 300 * x ^ 4

/-- Bézout cofactor of `f₁₃'`. -/
def bezB {K : Type*} [CommRing K] (x : K) : K :=
  111 - 278 * x + 87 * x ^ 2 - 21 * x ^ 3 + 86 * x ^ 4 - 50 * x ^ 5

theorem f13_bezout {K : Type*} [CommRing K] (x : K) :
    bezA x * f13 x + bezB x * f13' x = 104 := by
  unfold bezA bezB f13 f13'; ring

/-- Away from characteristics `2` and `13`, `f₁₃` and `f₁₃'` have no common zero. -/
theorem f13_no_double_root {K : Type*} [CommRing K] (h : (104 : K) ≠ 0) (x : K) :
    ¬ (f13 x = 0 ∧ f13' x = 0) := by
  rintro ⟨h1, h2⟩
  apply h
  rw [← f13_bezout x, h1, h2]; ring

open Polynomial in
/-- `f₁₃` as a polynomial. -/
noncomputable def f13Poly (K : Type*) [CommRing K] : K[X] :=
  X ^ 6 - 2 * X ^ 5 + X ^ 4 - 2 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1

open Polynomial in
theorem eval_f13Poly {K : Type*} [CommRing K] (x : K) : (f13Poly K).eval x = f13 x := by
  simp [f13Poly, f13]

open Polynomial in
theorem derivative_f13Poly (K : Type*) [CommRing K] :
    derivative (f13Poly K) = 6 * X ^ 5 - 10 * X ^ 4 + 4 * X ^ 3 - 6 * X ^ 2 + 12 * X - 4 := by
  simp only [f13Poly, derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
    derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat]
  simp only [map_ofNat]
  ring

open Polynomial in
/-- **The sextic `f₁₃` is separable over every field of characteristic not `2` or `13`.** -/
theorem f13Poly_separable {K : Type*} [Field K] (h : (104 : K) ≠ 0) : (f13Poly K).Separable := by
  have hb : (548 - 252 * X + 54 * X ^ 2 - 416 * X ^ 3 + 300 * X ^ 4 : K[X]) * f13Poly K +
      (111 - 278 * X + 87 * X ^ 2 - 21 * X ^ 3 + 86 * X ^ 4 - 50 * X ^ 5) *
        derivative (f13Poly K) = C 104 := by
    rw [derivative_f13Poly, f13Poly, map_ofNat]; ring
  refine ⟨C (104 : K)⁻¹ * (548 - 252 * X + 54 * X ^ 2 - 416 * X ^ 3 + 300 * X ^ 4),
    C (104 : K)⁻¹ * (111 - 278 * X + 87 * X ^ 2 - 21 * X ^ 3 + 86 * X ^ 4 - 50 * X ^ 5), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hb, ← C_mul, inv_mul_cancel₀ h, C_1]

open Polynomial in
theorem f13Poly_squarefree {K : Type*} [Field K] (h : (104 : K) ≠ 0) : Squarefree (f13Poly K) :=
  (f13Poly_separable h).squarefree

open Polynomial in
theorem f13Poly_separable_complex : (f13Poly ℂ).Separable := f13Poly_separable (by norm_num)

/-! ## The cover `X₁(13) → X_{±1,±5}(13)` has projective degree two (group theory)

`[±Γ_{±1,±5}(13) : ±Γ₁(13)] = 2`. This is the degree of the cover on compact curves, once that
degree is identified with the projective index, which is not done here. -/

theorem neg_one_not_mem_Gamma1_13 : (-1 : SL(2, ℤ)) ∉ Gamma1 13 := by
  rw [Gamma1_mem]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
    Matrix.one_apply_eq]
  decide

theorem neg_one_mem_gammaDelta_13_delta5 : (-1 : SL(2, ℤ)) ∈ gammaDelta 13 delta5 :=
  (neg_one_mem_gammaDelta_iff 13 delta5).mpr (neg_one_mem_maskSub validB_delta5)

theorem index_Gamma1_13 : (Gamma1 13).index = 168 := by
  rw [Gamma1_prime_index 13 (by norm_num)]

theorem index_gammaDelta_13_delta5 : (gammaDelta 13 delta5).index = 42 := by
  rw [index_gammaDelta, gamma0_index_13, index_delta5]

theorem projectiveIndex_Gamma1_13 : (Gamma1 13).projectiveIndex = 84 := by
  have := Subgroup.two_mul_projectiveIndex neg_one_not_mem_Gamma1_13
  rw [index_Gamma1_13] at this
  omega

theorem projectiveIndex_gammaDelta_13_delta5 : (gammaDelta 13 delta5).projectiveIndex = 42 := by
  rw [Subgroup.projectiveIndex_eq_index neg_one_mem_gammaDelta_13_delta5,
    index_gammaDelta_13_delta5]

/-- `±Γ₁(13) ≤ Γ_{±1,±5}(13)`. -/
theorem adjoinNegOne_Gamma1_13_le : (Gamma1 13).adjoinNegOne ≤ gammaDelta 13 delta5 := by
  rintro g (hg | hg)
  · exact gamma1_13_le_delta5 hg
  · simpa using mul_mem neg_one_mem_gammaDelta_13_delta5 (gamma1_13_le_delta5 hg)

/-- **`[Γ_{±1,±5}(13) : ±Γ₁(13)] = 2`**: the projective degree of `X₁(13) → X_{±1,±5}(13)`. -/
theorem relIndex_adjoinNegOne_Gamma1_13 :
    (Gamma1 13).adjoinNegOne.relIndex (gammaDelta 13 delta5) = 2 := by
  have h := Subgroup.relIndex_mul_index adjoinNegOne_Gamma1_13_le
  rw [← Subgroup.projectiveIndex_def, projectiveIndex_Gamma1_13,
    index_gammaDelta_13_delta5] at h
  omega

theorem projectiveIndex_Gamma1_13_eq_two_mul :
    (Gamma1 13).projectiveIndex = 2 * (gammaDelta 13 delta5).projectiveIndex := by
  rw [projectiveIndex_Gamma1_13, projectiveIndex_gammaDelta_13_delta5]

end Paper60.IndependentWork.SmallX1Models
