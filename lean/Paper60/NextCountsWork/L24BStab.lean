import Mathlib

/-! # The projective stabilizer of the canonical quartic of `X_Δ(24)`, `Δ = ⟨-1, 23, 5⟩`

The canonical model of `X_Δ(24)` (Table 1, row 2) is the plane quartic
`G₂(X, s, t) = 12X⁴ − 12X²st + 4s²t² − s⁴ − t⁴`
(coordinates `X = f₀`, `s = μ(h₁ + (1−r)h₂)`, `t = μ⁻¹(h₁ + (1+r)h₂)`, `r² = 3`, `μ⁴ = 2 + r`,
see `L24BCurve`).

Main result (`stab_classify`): every invertible `A` with `G₂ ∘ A = c · G₂` is a scalar multiple
of one of the eight matrices `Mat z`, `z ∈ T8`.  Same route as row 1 (`L24Stab`):
* a homology `v ↦ v − 2 (w·v) p` preserving `G₂` has centre `(1:0:0)` (axis `X = 0`) or a centre
  on `X = 0` with `p₂⁴ = p₁⁴` (`isCenter_of_homology`; the main elimination `alg_core` is a
  `grind` Gröbner certificate);
* conjugating `X ↦ −X` and the homologies with centres `(0:ζ:1)`, `ζ ∈ {1, −1, i}`, by `A`
  forces `A` to be block diagonal (`col_structure`);
* a block-diagonal `A` preserving `G₂` is `diag(1, e, e³)` or `(0, e; e³, 0)` on `(s, t)` with
  `e⁴ = 1`, up to scalars. -/

namespace Paper60.L24B

open Complex Matrix

/-- The quartic `G₂(X,s,t) = 12X⁴ − 12X²st + 4s²t² − s⁴ − t⁴`. -/
def Gq (v : Fin 3 → ℂ) : ℂ :=
  12 * v 0 ^ 4 - 12 * v 0 ^ 2 * v 1 * v 2 + 4 * v 1 ^ 2 * v 2 ^ 2 - v 1 ^ 4 - v 2 ^ 4

/-- The polar cubic `p · ∇G₂(u)`. -/
def polar (p u : Fin 3 → ℂ) : ℂ :=
  p 0 * (48 * u 0 ^ 3 - 24 * u 0 * u 1 * u 2) +
    p 1 * (-12 * u 0 ^ 2 * u 2 + 8 * u 1 * u 2 ^ 2 - 4 * u 1 ^ 3) +
    p 2 * (-12 * u 0 ^ 2 * u 1 + 8 * u 1 ^ 2 * u 2 - 4 * u 2 ^ 3)

/-- The gradient `∇G₂(p)`. -/
def grad (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![48 * p 0 ^ 3 - 24 * p 0 * p 1 * p 2, -12 * p 0 ^ 2 * p 2 + 8 * p 1 * p 2 ^ 2 - 4 * p 1 ^ 3,
    -12 * p 0 ^ 2 * p 1 + 8 * p 1 ^ 2 * p 2 - 4 * p 2 ^ 3]

theorem odd_part (p u : Fin 3 → ℂ) (x : ℂ) :
    Gq (u + x • p) - Gq (u - x • p) = 2 * x * polar p u + 2 * x ^ 3 * (grad p ⬝ᵥ u) := by
  simp only [Gq, polar, grad, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The odd part of `G₂` along `p` vanishes on the axis of a `G₂`-preserving homology. -/
theorem odd_vanish {p w : Fin 3 → ℂ} (hwp : w ⬝ᵥ p = 1)
    (hM : ∀ v, Gq (v - (2 * (w ⬝ᵥ v)) • p) = Gq v) {u : Fin 3 → ℂ} (hu : w ⬝ᵥ u = 0) :
    polar p u = 0 ∧ grad p ⬝ᵥ u = 0 := by
  have key : ∀ x : ℂ, Gq (u - x • p) = Gq (u + x • p) := by
    intro x
    have h := hM (u + x • p)
    have hd : w ⬝ᵥ (u + x • p) = x := by
      rw [dotProduct_add, dotProduct_smul, hu, hwp, smul_eq_mul]; ring
    rw [hd] at h
    rw [← h]
    congr 1
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := odd_part p u 1
  have h2 := odd_part p u 2
  rw [key 1, sub_self] at h1
  rw [key 2, sub_self] at h2
  constructor
  · linear_combination (-2 / 3 : ℂ) * h1 + (1 / 12 : ℂ) * h2
  · linear_combination (1 / 6 : ℂ) * h1 + (-1 / 12 : ℂ) * h2

/-- The centres of `G₂`-preserving homologies. -/
def IsCenter (p w : Fin 3 → ℂ) : Prop :=
  (p 1 = 0 ∧ p 2 = 0 ∧ w 1 = 0 ∧ w 2 = 0) ∨ (p 0 = 0 ∧ p 2 ^ 4 = p 1 ^ 4)

section Algebra

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The main elimination (a `grind` Gröbner certificate), in the chart `p = (1, σ, τ)`, with
`(a, b, c)` a quarter of `∇G₂(p)`. -/
theorem alg_core (σ τ a b c : ℂ) (ha : a ≠ 0) (hσ : σ ≠ 0)
    (ha_def : a = 12 - 6 * σ * τ) (hb_def : b = -3 * τ + 2 * σ * τ ^ 2 - σ ^ 3)
    (hc_def : c = -3 * σ + 2 * σ ^ 2 * τ - τ ^ 3)
    (E1 : -12 * b ^ 3 - 3 * a * b ^ 2 * τ - a ^ 3 * σ = 0)
    (E2 : -12 * c ^ 3 - 3 * a * c ^ 2 * σ - a ^ 3 * τ = 0)
    (E3 : -36 * b ^ 2 * c + 6 * a ^ 2 * b - 3 * a * (b ^ 2 * σ + 2 * b * c * τ) +
      2 * a ^ 3 * τ = 0)
    (E4 : -36 * b * c ^ 2 + 6 * a ^ 2 * c - 3 * a * (2 * b * c * σ + c ^ 2 * τ) +
      2 * a ^ 3 * σ = 0) :
    False := by
  grind

theorem alg_main (σ τ a b c : ℂ) (ha : a ≠ 0)
    (ha_def : a = 12 - 6 * σ * τ) (hb_def : b = -3 * τ + 2 * σ * τ ^ 2 - σ ^ 3)
    (hc_def : c = -3 * σ + 2 * σ ^ 2 * τ - τ ^ 3)
    (E1 : -12 * b ^ 3 - 3 * a * b ^ 2 * τ - a ^ 3 * σ = 0)
    (E2 : -12 * c ^ 3 - 3 * a * c ^ 2 * σ - a ^ 3 * τ = 0)
    (E3 : -36 * b ^ 2 * c + 6 * a ^ 2 * b - 3 * a * (b ^ 2 * σ + 2 * b * c * τ) +
      2 * a ^ 3 * τ = 0)
    (E4 : -36 * b * c ^ 2 + 6 * a ^ 2 * c - 3 * a * (2 * b * c * σ + c ^ 2 * τ) +
      2 * a ^ 3 * σ = 0) :
    σ = 0 ∧ τ = 0 := by
  have hσ : σ = 0 := by
    by_contra hσ
    exact alg_core σ τ a b c ha hσ ha_def hb_def hc_def E1 E2 E3 E4
  refine ⟨hσ, ?_⟩
  by_contra hτ
  exact alg_core τ σ a c b ha hτ (by rw [ha_def]; ring) (by rw [hc_def]; ring)
    (by rw [hb_def]; ring) E2 E1
    (by linear_combination E4) (by linear_combination E3)

theorem no_common_zero (σ τ : ℂ) (h0 : 48 - 24 * σ * τ = 0)
    (h1 : -12 * τ + 8 * σ * τ ^ 2 - 4 * σ ^ 3 = 0)
    (h2 : -12 * σ + 8 * σ ^ 2 * τ - 4 * τ ^ 3 = 0) : False := by
  have hm : σ * τ = 2 := by linear_combination -h0 / 24
  have e1 : τ = σ ^ 3 := by linear_combination h1 / 4 - 2 * τ * hm
  have e2 : σ = τ ^ 3 := by linear_combination h2 / 4 - 2 * σ * hm
  have h4 : σ ^ 4 = 2 := by linear_combination hm - σ * e1
  have h9 : σ = σ ^ 9 := by linear_combination e2 + (τ ^ 2 + τ * σ ^ 3 + σ ^ 6) * e1
  have hs : 3 * σ = 0 := by linear_combination -h9 - σ * (σ ^ 4 + 2) * h4
  have hs' : σ = 0 := by linear_combination hs / 3
  rw [hs'] at h4
  norm_num at h4

end Algebra

/-- In the chart `p = (1, σ, τ)`: a homology centre with axis `ker w` is `(1 : 0 : 0)`. -/
theorem normalized (σ τ : ℂ) (w : Fin 3 → ℂ)
    (H : ∀ u, w ⬝ᵥ u = 0 → polar ![1, σ, τ] u = 0 ∧ grad ![1, σ, τ] ⬝ᵥ u = 0) :
    σ = 0 ∧ τ = 0 := by
  have dot3 : ∀ a b : Fin 3 → ℂ, a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp [dotProduct, Fin.sum_univ_three]
  have hg : grad ![1, σ, τ] = ![48 - 24 * σ * τ, -12 * τ + 8 * σ * τ ^ 2 - 4 * σ ^ 3,
      -12 * σ + 8 * σ ^ 2 * τ - 4 * τ ^ 3] := by
    ext i; fin_cases i <;> simp [grad]
  have pol : ∀ u : Fin 3 → ℂ, polar ![1, σ, τ] u =
      (48 * u 0 ^ 3 - 24 * u 0 * u 1 * u 2) +
        σ * (-12 * u 0 ^ 2 * u 2 + 8 * u 1 * u 2 ^ 2 - 4 * u 1 ^ 3) +
        τ * (-12 * u 0 ^ 2 * u 1 + 8 * u 1 ^ 2 * u 2 - 4 * u 2 ^ 3) := fun u => by
    simp [polar]
  have c01 := (H ![w 1, -w 0, 0] (by rw [dot3]; simp; ring)).2
  have c02 := (H ![w 2, 0, -w 0] (by rw [dot3]; simp; ring)).2
  rw [hg, dot3] at c01 c02
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at c01 c02
  set g0 := 48 - 24 * σ * τ with hg0
  set g1 := -12 * τ + 8 * σ * τ ^ 2 - 4 * σ ^ 3 with hg1
  set g2 := -12 * σ + 8 * σ ^ 2 * τ - 4 * τ ^ 3 with hg2
  by_cases hG0 : g0 = 0
  · by_cases hw0 : w 0 = 0
    · have h := (H ![1, 0, 0] (by rw [dot3]; simp [hw0])).1
      rw [pol] at h
      simp at h
    · have h1 : g1 = 0 := by
        have : w 0 * g1 = 0 := by linear_combination -c01 + w 1 * hG0
        exact (mul_eq_zero.mp this).resolve_left hw0
      have h2 : g2 = 0 := by
        have : w 0 * g2 = 0 := by linear_combination -c02 + w 2 * hG0
        exact (mul_eq_zero.mp this).resolve_left hw0
      exact (no_common_zero σ τ hG0 h1 h2).elim
  · have hs := (H ![-g1, g0, 0] (by rw [dot3]; simp; linear_combination c01)).1
    have ht := (H ![-g2, 0, g0] (by rw [dot3]; simp; linear_combination c02)).1
    have hp := (H ![-g1 - g2, g0, g0] (by rw [dot3]; simp; linear_combination c01 + c02)).1
    have hm := (H ![-g1 + g2, g0, -g0] (by rw [dot3]; simp; linear_combination c01 - c02)).1
    rw [pol] at hs ht hp hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hs ht hp hm
    refine alg_main σ τ (g0 / 4) (g1 / 4) (g2 / 4) (fun h => hG0 (by linear_combination 4 * h))
      (by rw [hg0]; ring) (by rw [hg1]; ring) (by rw [hg2]; ring) ?_ ?_ ?_ ?_
    · linear_combination hs / 256
    · linear_combination ht / 256
    · linear_combination (hp - hm) / 512 - ht / 256
    · linear_combination (hp + hm) / 512 - hs / 256

/-- **Centres of `G₂`-preserving homologies**: the centre is `(1:0:0)` (and then the axis is
`X = 0`), or it lies on `X = 0` with `p₂⁴ = p₁⁴`. -/
theorem isCenter_of_homology {p w : Fin 3 → ℂ} (hwp : w ⬝ᵥ p = 1)
    (hM : ∀ v, Gq (v - (2 * (w ⬝ᵥ v)) • p) = Gq v) : IsCenter p w := by
  have H := fun u (hu : w ⬝ᵥ u = 0) => odd_vanish hwp hM hu
  have dot3 : ∀ a b : Fin 3 → ℂ, a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp [dotProduct, Fin.sum_univ_three]
  have c01 := (H ![w 1, -w 0, 0] (by rw [dot3]; simp; ring)).2
  have c02 := (H ![w 2, 0, -w 0] (by rw [dot3]; simp; ring)).2
  have c12 := (H ![0, w 2, -w 1] (by rw [dot3]; simp; ring)).2
  rw [dot3] at c01 c02 c12
  simp only [grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c01 c02 c12
  rw [dot3] at hwp
  by_cases hp0 : p 0 = 0
  · right
    refine ⟨hp0, ?_⟩
    rw [hp0] at c01 c02 c12 hwp
    have hne : 8 * p 1 * p 2 ^ 2 - 4 * p 1 ^ 3 ≠ 0 ∨ 8 * p 1 ^ 2 * p 2 - 4 * p 2 ^ 3 ≠ 0 := by
      by_contra h
      push Not at h
      have hp12 : p 1 = 0 ∧ p 2 = 0 := by
        obtain ⟨h1, h2⟩ := h
        by_cases hq : p 1 = 0
        · refine ⟨hq, ?_⟩
          rw [hq] at h2
          have : p 2 ^ 3 = 0 := by linear_combination -h2 / 4
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        · have e : p 1 ^ 2 = 2 * p 2 ^ 2 := by
            have : p 1 * (2 * p 2 ^ 2 - p 1 ^ 2) = 0 := by linear_combination h1 / 4
            linear_combination -((mul_eq_zero.mp this).resolve_left hq)
          have : p 2 ^ 3 = 0 := by linear_combination h2 / 12 - 2 * p 2 * e / 3
          have hz : p 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
          rw [hz] at e
          have h12 : p 1 ^ 2 = 0 := by linear_combination e
          exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h12) hq
      rw [hp12.1, hp12.2] at hwp
      simp at hwp
    have hw0 : w 0 = 0 := by
      rcases hne with h | h
      · have : (8 * p 1 * p 2 ^ 2 - 4 * p 1 ^ 3) * w 0 = 0 := by linear_combination -c01
        exact (mul_eq_zero.mp this).resolve_left h
      · have : (8 * p 1 ^ 2 * p 2 - 4 * p 2 ^ 3) * w 0 = 0 := by linear_combination -c02
        exact (mul_eq_zero.mp this).resolve_left h
    have hx : ∀ x : ℂ, polar p ![x, 8 * p 1 ^ 2 * p 2 - 4 * p 2 ^ 3,
        -(8 * p 1 * p 2 ^ 2 - 4 * p 1 ^ 3)] = 0 := fun x =>
      (H _ (by
        rw [dot3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hw0]
        linear_combination -c12)).1
    have h0 := hx 0
    have h1 := hx 1
    simp only [polar, hp0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1
    linear_combination (h1 - h0) / 48
  · left
    have hq : ∀ u, w ⬝ᵥ u = 0 →
        polar ![1, p 1 / p 0, p 2 / p 0] u = 0 ∧ grad ![1, p 1 / p 0, p 2 / p 0] ⬝ᵥ u = 0 := by
      intro u hu
      obtain ⟨h1, h2⟩ := H u hu
      constructor
      · have e : polar p u = p 0 * polar ![1, p 1 / p 0, p 2 / p 0] u := by
          simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp
        rw [e] at h1
        exact (mul_eq_zero.mp h1).resolve_left hp0
      · have e : grad p ⬝ᵥ u = p 0 ^ 3 * (grad ![1, p 1 / p 0, p 2 / p 0] ⬝ᵥ u) := by
          rw [dot3, dot3]
          simp only [grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp
        rw [e] at h2
        exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 hp0)
    obtain ⟨h1, h2⟩ := normalized _ _ w hq
    have hp1 : p 1 = 0 := by simpa [hp0] using h1
    have hp2 : p 2 = 0 := by simpa [hp0] using h2
    rw [hp1, hp2] at c01 c02
    refine ⟨hp1, hp2, ?_, ?_⟩
    · have : 48 * p 0 ^ 3 * w 1 = 0 := by linear_combination c01
      simpa [hp0] using this
    · have : 48 * p 0 ^ 3 * w 2 = 0 := by linear_combination c02
      simpa [hp0] using this

/-- Conjugating a `G₂`-preserving homology by a `G₂`-scaling matrix gives a `G₂`-preserving
homology, with centre `A q` and axis `w ᵥ* A⁻¹`. -/
theorem conj_homology (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsUnit A.det) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * Gq v) (q w : Fin 3 → ℂ) (hqw : w ⬝ᵥ q = 1)
    (hT : ∀ y, Gq (y - (2 * (w ⬝ᵥ y)) • q) = Gq y) :
    (w ᵥ* A⁻¹) ⬝ᵥ (A *ᵥ q) = 1 ∧
      ∀ v, Gq (v - (2 * ((w ᵥ* A⁻¹) ⬝ᵥ v)) • (A *ᵥ q)) = Gq v := by
  have hAA : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hAA' : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  refine ⟨?_, fun v => ?_⟩
  · rw [← dotProduct_mulVec, mulVec_mulVec, hAA, one_mulVec, hqw]
  · set y := A⁻¹ *ᵥ v
    have hv : v = A *ᵥ y := by rw [mulVec_mulVec, hAA', one_mulVec]
    rw [← dotProduct_mulVec]
    change Gq (v - (2 * (w ⬝ᵥ y)) • (A *ᵥ q)) = Gq v
    have : v - (2 * (w ⬝ᵥ y)) • (A *ᵥ q) = A *ᵥ (y - (2 * (w ⬝ᵥ y)) • q) := by
      rw [mulVec_sub, mulVec_smul, ← hv]
    rw [this, hG, hT, ← hG, ← hv]

/-- The diamond involution `X ↦ −X`. -/
theorem delta_homology :
    (![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ ![1, 0, 0] = 1 ∧
      ∀ y : Fin 3 → ℂ, Gq (y - (2 * ((![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ y)) • ![1, 0, 0]) = Gq y := by
  refine ⟨by simp [dotProduct, Fin.sum_univ_three], fun y => ?_⟩
  simp [Gq, dotProduct, Fin.sum_univ_three]
  ring

/-- The homologies `(X, s, t) ↦ (X, −ζt, −ζ³s)` with centre `(0 : ζ : 1)`, `ζ⁴ = 1`. -/
theorem zeta_homology {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    (![0, ζ ^ 3 / 2, 1 / 2] : Fin 3 → ℂ) ⬝ᵥ ![0, ζ, 1] = 1 ∧
      ∀ y : Fin 3 → ℂ,
        Gq (y - (2 * ((![0, ζ ^ 3 / 2, 1 / 2] : Fin 3 → ℂ) ⬝ᵥ y)) • ![0, ζ, 1]) = Gq y := by
  refine ⟨?_, fun y => ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination (1 / 2 : ℂ) * hζ
  · simp only [Gq, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have e0 : y 0 - 2 * (0 * y 0 + ζ ^ 3 / 2 * y 1 + 1 / 2 * y 2) * 0 = y 0 := by ring
    have e1 : y 1 - 2 * (0 * y 0 + ζ ^ 3 / 2 * y 1 + 1 / 2 * y 2) * ζ = -ζ * y 2 := by
      linear_combination -y 1 * hζ
    have e2 : y 2 - 2 * (0 * y 0 + ζ ^ 3 / 2 * y 1 + 1 / 2 * y 2) * 1 = -ζ ^ 3 * y 1 := by ring
    rw [e0, e1, e2]
    linear_combination (-12 * y 0 ^ 2 * y 1 * y 2 + 4 * y 1 ^ 2 * y 2 ^ 2 * (ζ ^ 4 + 1) -
      y 2 ^ 4 - y 1 ^ 4 * (ζ ^ 8 + ζ ^ 4 + 1)) * hζ

/-- **The first column**: a `G₂`-scaling invertible matrix fixes `(1 : 0 : 0)` and preserves the
line `X = 0`. -/
theorem col_structure (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * Gq v) :
    A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 0 1 = 0 ∧ A 0 2 = 0 := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have mv : ∀ v : Fin 3 → ℂ, ∀ i, (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 :=
    fun v i => by simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hdet := Matrix.det_fin_three A
  obtain ⟨hwp, hM⟩ := conj_homology A hU c hG _ _ delta_homology.1 delta_homology.2
  have hc := isCenter_of_homology hwp hM
  simp only [IsCenter, mv] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_zero, add_zero] at hc
  have hZ : ∀ ζ : ℂ, ζ ^ 4 = 1 →
      (A 1 1 * ζ + A 1 2 = 0 ∧ A 2 1 * ζ + A 2 2 = 0) ∨ A 0 1 * ζ + A 0 2 = 0 := by
    intro ζ hζ
    obtain ⟨h1, h2⟩ := conj_homology A hU c hG _ _ (zeta_homology hζ).1 (zeta_homology hζ).2
    have hc' := isCenter_of_homology h1 h2
    simp only [IsCenter, mv] at hc'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, zero_add] at hc'
    rcases hc' with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h.1
  have hz1 := hZ 1 (by norm_num)
  have hz2 := hZ (-1) (by norm_num)
  have hz3 := hZ I (by rw [I_pow_four])
  have n12 : (1 : ℂ) - -1 ≠ 0 := by norm_num
  have n13 : (1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have n23 : (-1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have killS : ∀ ζ ζ' : ℂ, ζ - ζ' ≠ 0 → (A 1 1 * ζ + A 1 2 = 0 ∧ A 2 1 * ζ + A 2 2 = 0) →
      (A 1 1 * ζ' + A 1 2 = 0 ∧ A 2 1 * ζ' + A 2 2 = 0) → False := by
    intro ζ ζ' hne h h'
    have a11 : A 1 1 = 0 := by
      have : A 1 1 * (ζ - ζ') = 0 := by linear_combination h.1 - h'.1
      exact (mul_eq_zero.mp this).resolve_right hne
    have a21 : A 2 1 = 0 := by
      have : A 2 1 * (ζ - ζ') = 0 := by linear_combination h.2 - h'.2
      exact (mul_eq_zero.mp this).resolve_right hne
    have a12 : A 1 2 = 0 := by simpa [a11] using h.1
    have a22 : A 2 2 = 0 := by simpa [a21] using h.2
    apply hA
    rw [hdet, a11, a21, a12, a22]
    ring
  have killF : A 0 0 = 0 → ∀ ζ ζ' : ℂ, ζ - ζ' ≠ 0 → A 0 1 * ζ + A 0 2 = 0 →
      A 0 1 * ζ' + A 0 2 = 0 → False := by
    intro h00 ζ ζ' hne h h'
    have a01 : A 0 1 = 0 := by
      have : A 0 1 * (ζ - ζ') = 0 := by linear_combination h - h'
      exact (mul_eq_zero.mp this).resolve_right hne
    have a02 : A 0 2 = 0 := by simpa [a01] using h
    apply hA
    rw [hdet, h00, a01, a02]
    ring
  rcases hc with ⟨h10, h20, w1, w2⟩ | ⟨h00, -⟩
  · have hAA : A⁻¹ * A = 1 := nonsing_inv_mul A hU
    have vm : ∀ j, ((![1, 0, 0] : Fin 3 → ℂ) ᵥ* A⁻¹) j = A⁻¹ 0 j := fun j => by
      simp [vecMul, dotProduct, Fin.sum_univ_three]
    simp only [vm] at w1 w2
    have e : ∀ k, (A⁻¹ * A) 0 k = A⁻¹ 0 0 * A 0 k := fun k => by
      simp [Matrix.mul_apply, Fin.sum_univ_three, w1, w2]
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    rw [hAA] at e0 e1 e2
    simp at e0 e1 e2
    have hinv : A⁻¹ 0 0 ≠ 0 := by rintro h; rw [h] at e0; simp at e0
    exact ⟨h10, h20, e1.resolve_left hinv, e2.resolve_left hinv⟩
  · exfalso
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> rcases hz3 with h3 | h3
    · exact killS _ _ n12 h1 h2
    · exact killS _ _ n12 h1 h2
    · exact killS _ _ n13 h1 h3
    · exact killF h00 _ _ n23 h2 h3
    · exact killS _ _ n23 h2 h3
    · exact killF h00 _ _ n13 h1 h3
    · exact killF h00 _ _ n12 h1 h2
    · exact killF h00 _ _ n12 h1 h2

/-- The eight projective symmetries: `diag(1, e, e³)` and `(s, t) ↦ (e t, e³ s)`, `e⁴ = 1`. -/
def Mat (z : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, z.1, z.2; 0, z.2 ^ 3, z.1 ^ 3]

/-- The parameter set of the eight symmetries. -/
noncomputable def T8 : Finset (ℂ × ℂ) :=
  ((Polynomial.nthRoots 4 (1 : ℂ)).toFinset ×ˢ {0}) ∪
    ({0} ×ˢ (Polynomial.nthRoots 4 (1 : ℂ)).toFinset)

theorem card_T8 : T8.card ≤ 8 := by
  classical
  unfold T8
  refine (Finset.card_union_le _ _).trans ?_
  simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul]
  have h1 := (Multiset.toFinset_card_le (Polynomial.nthRoots 4 (1 : ℂ))).trans
    (Polynomial.card_nthRoots 4 (1 : ℂ))
  omega

/-- **The projective stabilizer of `G₂`**: every invertible `A` with `G₂ ∘ A = c · G₂` is
`A₀₀ · Mat z` for some `z ∈ T8`. -/
theorem stab_classify (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * Gq v) : ∃ z ∈ T8, A = A 0 0 • Mat z := by
  obtain ⟨h10, h20, h01, h02⟩ := col_structure A hA c hG
  have mv : ∀ v : Fin 3 → ℂ, Gq (A *ᵥ v) = 12 * (A 0 0 * v 0) ^ 4 -
      12 * (A 0 0 * v 0) ^ 2 * (A 1 1 * v 1 + A 1 2 * v 2) * (A 2 1 * v 1 + A 2 2 * v 2) +
      4 * (A 1 1 * v 1 + A 1 2 * v 2) ^ 2 * (A 2 1 * v 1 + A 2 2 * v 2) ^ 2 -
      (A 1 1 * v 1 + A 1 2 * v 2) ^ 4 - (A 2 1 * v 1 + A 2 2 * v 2) ^ 4 := fun v => by
    simp [Gq, mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h01, h02]
  have hdet : A.det = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) := by
    rw [Matrix.det_fin_three, h10, h20, h01, h02]; ring
  have ha : A 0 0 ≠ 0 := by intro h; apply hA; rw [hdet, h, zero_mul]
  have ev : ∀ x s t : ℂ, Gq (A *ᵥ ![x, s, t]) = c * Gq ![x, s, t] := fun x s t => hG _
  have e100 := ev 1 0 0
  have e010 := ev 0 1 0
  have e001 := ev 0 0 1
  have e110 := ev 1 1 0
  have e101 := ev 1 0 1
  have e011 := ev 0 1 1
  have e111 := ev 1 1 1
  simp only [mv] at e100 e010 e001 e110 e101 e011 e111
  simp only [Gq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e100 e010 e001 e110 e101 e011 e111
  generalize ha_eq : A 0 0 = a at e100 e010 e001 e110 e101 e011 e111 ha
  have hc : c = a ^ 4 := by linear_combination -e100 / 12
  subst hc
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have l10 : A 1 1 * A 2 1 = 0 := by
    have : a ^ 2 * (A 1 1 * A 2 1) = 0 := by linear_combination (-e110 + e010) / 12
    exact (mul_eq_zero.mp this).resolve_left ha2
  have l01 : A 1 2 * A 2 2 = 0 := by
    have : a ^ 2 * (A 1 2 * A 2 2) = 0 := by linear_combination (-e101 + e001) / 12
    exact (mul_eq_zero.mp this).resolve_left ha2
  have l11 : A 1 1 * A 2 2 + A 1 2 * A 2 1 = a ^ 2 := by
    have : a ^ 2 * (A 1 1 * A 2 2 + A 1 2 * A 2 1 - a ^ 2) = 0 := by
      linear_combination (-e111 + e011) / 12 - a ^ 2 * l10 - a ^ 2 * l01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2)
  rcases mul_eq_zero.mp l10 with h11 | h21
  · -- antidiagonal block
    have h12 : A 1 2 ≠ 0 := by
      intro h; apply ha2; rw [← l11, h11, h]; ring
    have h22 : A 2 2 = 0 := (mul_eq_zero.mp l01).resolve_left h12
    set e := A 1 2 / a with he_def
    have hA12 : A 1 2 = a * e := by rw [he_def]; field_simp
    have he0 : e ≠ 0 := by rintro h; rw [h, mul_zero] at hA12; exact h12 hA12
    have he : e ^ 4 = 1 := by
      have : a ^ 4 * (e ^ 4 - 1) = 0 := by
        rw [hA12, h22] at e001; linear_combination -e001
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 ha))
    have e1 : e * A 2 1 = a := by
      have : a * (e * A 2 1 - a) = 0 := by
        rw [h11, hA12] at l11; linear_combination l11
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
    have h21 : A 2 1 = a * e ^ 3 := by
      apply mul_left_cancel₀ he0
      rw [e1]; linear_combination -a * he
    refine ⟨(0, e), ?_, ?_⟩
    · simp [T8, Polynomial.mem_nthRoots (by norm_num : 0 < 4), he]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mat, h10, h20, h01, h02, h11, h22, h21, hA12, ha_eq]
  · -- diagonal block
    have h11 : A 1 1 ≠ 0 := by
      intro h; apply ha2; rw [← l11, h, h21]; ring
    have h22 : A 2 2 ≠ 0 := by
      intro h; apply ha2; rw [← l11, h, h21]; ring
    have h12 : A 1 2 = 0 := (mul_eq_zero.mp l01).resolve_right h22
    set e := A 1 1 / a with he_def
    have hA11 : A 1 1 = a * e := by rw [he_def]; field_simp
    have he0 : e ≠ 0 := by rintro h; rw [h, mul_zero] at hA11; exact h11 hA11
    have he : e ^ 4 = 1 := by
      have : a ^ 4 * (e ^ 4 - 1) = 0 := by
        rw [hA11, h21] at e010; linear_combination -e010
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 ha))
    have e1 : e * A 2 2 = a := by
      have : a * (e * A 2 2 - a) = 0 := by
        rw [h12, hA11] at l11; linear_combination l11
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
    have h22' : A 2 2 = a * e ^ 3 := by
      apply mul_left_cancel₀ he0
      rw [e1]; linear_combination -a * he
    refine ⟨(e, 0), ?_, ?_⟩
    · simp [T8, Polynomial.mem_nthRoots (by norm_num : 0 < 4), he]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Mat, h10, h20, h01, h02, h12, h21, h22', hA11, ha_eq]

end Paper60.L24B

#print axioms Paper60.L24B.alg_main
#print axioms Paper60.L24B.isCenter_of_homology
#print axioms Paper60.L24B.stab_classify
