import Mathlib

/-! # The projective stabilizer of the canonical quartic of `X_Δ(24)`, `Δ = ⟨-1, 17, 7⟩`

The canonical model of `X_Δ(24)` (Table 1, row 1) is the plane quartic
`G(X, s, t) = 4X⁴ − 4X²st + i(s⁴ − t⁴)` (coordinates `X = f₀`, `s = g₁ + (1+i) g₂`,
`t = g₁ + (1-i) g₂`, for the weight-two eta quotients `f₀, g₁, g₂` on `Γ_Δ(24)`).

Main result (`stab_classify`): every invertible `A` with `G ∘ A = c · G` is a scalar multiple of
one of the eight matrices `Mat z`, `z ∈ T8`.

Route:
* a homology involution `v ↦ v − 2 (w·v) p` preserving `G` has its centre `p` at `(1:0:0)`
  (and then axis `X = 0`) or on the line `X = 0` with `p₁⁴ + p₂⁴ = 0` (`isCenter_of_homology`);
* conjugating the five homologies of the modular `D₄` by `A`, the first column of `A` is a centre,
  and the images of the four centres on `X = 0` are centres; this forces `A (1:0:0) = (1:0:0)`
  (`col_zero`), and then `A` is block diagonal (`block_of_stab`);
* a block-diagonal `A` preserving `G` is `diag(1, b, b³)` with `b⁴ = 1` or the
  antidiagonal block `(0, e; −e³, 0)` with `e⁴ = −1`, up to scalars. -/

namespace Paper60.L24

open Complex Matrix

/-- The quartic `G(X,s,t) = 4X⁴ − 4X²st + i(s⁴ − t⁴)`. -/
def Gq (v : Fin 3 → ℂ) : ℂ := 4 * v 0 ^ 4 - 4 * v 0 ^ 2 * v 1 * v 2 + I * (v 1 ^ 4 - v 2 ^ 4)

/-- The polar cubic `p · ∇G(u)`. -/
def polar (p u : Fin 3 → ℂ) : ℂ :=
  p 0 * (16 * u 0 ^ 3 - 8 * u 0 * u 1 * u 2) + p 1 * (-4 * u 0 ^ 2 * u 2 + 4 * I * u 1 ^ 3) +
    p 2 * (-4 * u 0 ^ 2 * u 1 - 4 * I * u 2 ^ 3)

/-- The gradient `∇G(p)`. -/
def grad (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![16 * p 0 ^ 3 - 8 * p 0 * p 1 * p 2, -4 * p 0 ^ 2 * p 2 + 4 * I * p 1 ^ 3,
    -4 * p 0 ^ 2 * p 1 - 4 * I * p 2 ^ 3]

theorem odd_part (p u : Fin 3 → ℂ) (x : ℂ) :
    Gq (u + x • p) - Gq (u - x • p) = 2 * x * polar p u + 2 * x ^ 3 * (grad p ⬝ᵥ u) := by
  simp only [Gq, polar, grad, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The odd part of `G` along `p` vanishes on the axis of a `G`-preserving homology. -/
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

/-- The centres of `G`-preserving homologies. -/
def IsCenter (p w : Fin 3 → ℂ) : Prop :=
  (p 1 = 0 ∧ p 2 = 0 ∧ w 1 = 0 ∧ w 2 = 0) ∨ (p 0 = 0 ∧ p 1 ^ 4 + p 2 ^ 4 = 0)

section Algebra

/-- The main elimination, in the normalized chart `p = (1, σ, τ)`, with `a = 4 − 2στ`,
`b = −τ + iσ³`, `c = −σ − iτ³` (a quarter of the gradient). -/
theorem alg_main (σ τ : ℂ) (ha : 4 - 2 * σ * τ ≠ 0)
    (c3 : -4 * (-τ + I * σ ^ 3) ^ 3 - (4 - 2 * σ * τ) * (-τ + I * σ ^ 3) ^ 2 * τ +
      I * (4 - 2 * σ * τ) ^ 3 * σ = 0)
    (c0 : -4 * (-σ - I * τ ^ 3) ^ 3 - (4 - 2 * σ * τ) * (-σ - I * τ ^ 3) ^ 2 * σ -
      I * (4 - 2 * σ * τ) ^ 3 * τ = 0)
    (c2 : -12 * (-τ + I * σ ^ 3) ^ 2 * (-σ - I * τ ^ 3) +
      2 * (4 - 2 * σ * τ) ^ 2 * (-τ + I * σ ^ 3) -
      (4 - 2 * σ * τ) * ((-τ + I * σ ^ 3) ^ 2 * σ +
        2 * (-τ + I * σ ^ 3) * (-σ - I * τ ^ 3) * τ) = 0)
    (c1 : -12 * (-τ + I * σ ^ 3) * (-σ - I * τ ^ 3) ^ 2 +
      2 * (4 - 2 * σ * τ) ^ 2 * (-σ - I * τ ^ 3) -
      (4 - 2 * σ * τ) * (2 * (-τ + I * σ ^ 3) * (-σ - I * τ ^ 3) * σ +
        (-σ - I * τ ^ 3) ^ 2 * τ) = 0) :
    σ = 0 ∧ τ = 0 := by
  have hI : I ≠ 0 := I_ne_zero
  have hI2 := I_sq
  by_cases hσ : σ = 0
  · subst hσ
    refine ⟨rfl, ?_⟩
    grind
  by_cases hτ : τ = 0
  · subst hτ
    exact absurd (show σ = 0 by grind) hσ
  generalize ha_def : 4 - 2 * σ * τ = a at ha c3 c0 c2 c1
  generalize hb_def : -τ + I * σ ^ 3 = b at c3 c0 c2 c1
  generalize hc_def : -σ - I * τ ^ 3 = c at c3 c0 c2 c1
  have hb : b ≠ 0 := by
    rintro rfl
    have : I * a ^ 3 * σ = 0 := by linear_combination c3
    simp [hI, ha, hσ] at this
  have hc : c ≠ 0 := by
    rintro rfl
    have : I * a ^ 3 * τ = 0 := by linear_combination -c0
    simp [hI, ha, hτ] at this
  have K2 : -12 * b * c + 2 * a ^ 2 - a * b * σ - 2 * a * c * τ = 0 := by
    have h : b * (-12 * b * c + 2 * a ^ 2 - a * b * σ - 2 * a * c * τ) = 0 := by
      linear_combination c2
    exact (mul_eq_zero.mp h).resolve_left hb
  have K1 : -12 * b * c + 2 * a ^ 2 - 2 * a * b * σ - a * c * τ = 0 := by
    have h : c * (-12 * b * c + 2 * a ^ 2 - 2 * a * b * σ - a * c * τ) = 0 := by
      linear_combination c1
    exact (mul_eq_zero.mp h).resolve_left hc
  have hE : b * σ = c * τ := by
    have h : a * (b * σ - c * τ) = 0 := by linear_combination K2 - K1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
  have h4 : σ ^ 4 + τ ^ 4 = 0 := by
    have h : I * (σ ^ 4 + τ ^ 4) = 0 := by
      linear_combination hE + σ * hb_def - τ * hc_def
    exact (mul_eq_zero.mp h).resolve_left hI
  have hc3' : 2 * b ^ 2 * (2 * I * σ ^ 2 - τ ^ 2) = I * a ^ 3 := by
    have h : σ * (-2 * b ^ 2 * (2 * I * σ ^ 2 - τ ^ 2) + I * a ^ 3) = 0 := by
      linear_combination c3 - b ^ 2 * (4 * hb_def + τ * ha_def)
    have := (mul_eq_zero.mp h).resolve_left hσ
    linear_combination -this
  have hB : -12 * (b * σ) ^ 2 + 2 * a ^ 2 * (σ * τ) - 3 * a * (b * σ) * (σ * τ) = 0 := by
    linear_combination (σ * τ) * K1 - (12 * b * σ + a * σ * τ) * hE
  have hm : σ * τ ≠ 0 := mul_ne_zero hσ hτ
  have ha' : a = 4 - 2 * (σ * τ) := by rw [← ha_def]; ring
  have hcases : (τ ^ 2 - I * σ ^ 2) * (τ ^ 2 + I * σ ^ 2) = 0 := by
    linear_combination h4 + (-σ ^ 4) * hI2
  rcases mul_eq_zero.mp hcases with h | h
  · -- `τ² = iσ²`: `bσ = m² − m` and `2(bσ)² = a³`
    have hbs : b * σ = (σ * τ) ^ 2 - σ * τ := by
      linear_combination (-σ) * hb_def - σ ^ 2 * h
    have hA : 2 * (b * σ) ^ 2 = a ^ 3 := by
      have h' : I * (2 * (b * σ) ^ 2 - a ^ 3) = 0 := by
        linear_combination hc3' + 2 * b ^ 2 * h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hI)
    rw [hbs, ha'] at hA hB
    generalize σ * τ = m at hA hB hm
    have hB' : -12 * m * (m - 1) ^ 2 + 2 * (4 - 2 * m) ^ 2 -
        3 * (4 - 2 * m) * (m ^ 2 - m) = 0 := by
      have h' : m * (-12 * m * (m - 1) ^ 2 + 2 * (4 - 2 * m) ^ 2 -
          3 * (4 - 2 * m) * (m ^ 2 - m)) = 0 := by linear_combination hB
      exact (mul_eq_zero.mp h').resolve_left hm
    exfalso
    grind
  · -- `τ² = −iσ²`: `bσ = −m − m²` and `6(bσ)² = a³`
    have hbs : b * σ = -(σ * τ) ^ 2 - σ * τ := by
      linear_combination (-σ) * hb_def + σ ^ 2 * h
    have hA : 6 * (b * σ) ^ 2 = a ^ 3 := by
      have h' : I * (6 * (b * σ) ^ 2 - a ^ 3) = 0 := by
        linear_combination hc3' + 2 * b ^ 2 * h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hI)
    rw [hbs, ha'] at hA hB
    generalize σ * τ = m at hA hB hm
    have hB' : -12 * m * (m + 1) ^ 2 + 2 * (4 - 2 * m) ^ 2 +
        3 * (4 - 2 * m) * (m ^ 2 + m) = 0 := by
      have h' : m * (-12 * m * (m + 1) ^ 2 + 2 * (4 - 2 * m) ^ 2 +
          3 * (4 - 2 * m) * (m ^ 2 + m)) = 0 := by linear_combination hB
      exact (mul_eq_zero.mp h').resolve_left hm
    exfalso
    grind

end Algebra

/-- In the chart `p = (1, σ, τ)`: a homology centre with axis `ker w` is `(1 : 0 : 0)`. -/
theorem normalized (σ τ : ℂ) (w : Fin 3 → ℂ)
    (H : ∀ u, w ⬝ᵥ u = 0 → polar ![1, σ, τ] u = 0 ∧ grad ![1, σ, τ] ⬝ᵥ u = 0) :
    σ = 0 ∧ τ = 0 := by
  have hI2 := I_sq
  have dot3 : ∀ a b : Fin 3 → ℂ, a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp [dotProduct, Fin.sum_univ_three]
  have hg : grad ![1, σ, τ] = ![16 - 8 * σ * τ, -4 * τ + 4 * I * σ ^ 3,
      -4 * σ - 4 * I * τ ^ 3] := by
    ext i; fin_cases i <;> simp [grad]
  have pol : ∀ u : Fin 3 → ℂ, polar ![1, σ, τ] u =
      (16 * u 0 ^ 3 - 8 * u 0 * u 1 * u 2) + σ * (-4 * u 0 ^ 2 * u 2 + 4 * I * u 1 ^ 3) +
        τ * (-4 * u 0 ^ 2 * u 1 - 4 * I * u 2 ^ 3) := fun u => by simp [polar]
  -- the gradient is proportional to `w`
  have c01 := (H ![w 1, -w 0, 0] (by rw [dot3]; simp; ring)).2
  have c02 := (H ![w 2, 0, -w 0] (by rw [dot3]; simp; ring)).2
  rw [hg, dot3] at c01 c02
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at c01 c02
  by_cases hG0 : 16 - 8 * σ * τ = 0
  · by_cases hw0 : w 0 = 0
    · have h := (H ![1, 0, 0] (by rw [dot3]; simp [hw0])).1
      rw [pol] at h
      simp at h
    · have h1 : -4 * τ + 4 * I * σ ^ 3 = 0 := by
        have : w 0 * (-4 * τ + 4 * I * σ ^ 3) = 0 := by
          linear_combination -c01 + w 1 * hG0
        exact (mul_eq_zero.mp this).resolve_left hw0
      have h2 : -4 * σ - 4 * I * τ ^ 3 = 0 := by
        have : w 0 * (-4 * σ - 4 * I * τ ^ 3) = 0 := by
          linear_combination -c02 + w 2 * hG0
        exact (mul_eq_zero.mp this).resolve_left hw0
      exfalso
      grind
  · -- four points of the axis, and the binary cubic `polar p` restricted to it
    have hs := (H ![-(-4 * τ + 4 * I * σ ^ 3), 16 - 8 * σ * τ, 0]
      (by rw [dot3]; simp; linear_combination c01)).1
    have ht := (H ![-(-4 * σ - 4 * I * τ ^ 3), 0, 16 - 8 * σ * τ]
      (by rw [dot3]; simp; linear_combination c02)).1
    have hp := (H ![-(-4 * τ + 4 * I * σ ^ 3) - (-4 * σ - 4 * I * τ ^ 3), 16 - 8 * σ * τ,
      16 - 8 * σ * τ] (by rw [dot3]; simp; linear_combination c01 + c02)).1
    have hm := (H ![-(-4 * τ + 4 * I * σ ^ 3) + (-4 * σ - 4 * I * τ ^ 3), 16 - 8 * σ * τ,
      -(16 - 8 * σ * τ)] (by rw [dot3]; simp; linear_combination c01 - c02)).1
    rw [pol] at hs ht hp hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hs ht hp hm
    refine alg_main σ τ (fun h => hG0 (by linear_combination 4 * h)) ?_ ?_ ?_ ?_
    · linear_combination hs / 256
    · linear_combination ht / 256
    · linear_combination (hp - hm) / 512 - ht / 256
    · linear_combination (hp + hm) / 512 - hs / 256

/-- **Centres of `G`-preserving homologies**: the centre is `(1:0:0)` (and then the axis is
`X = 0`), or it lies on `X = 0` with `p₁⁴ + p₂⁴ = 0`. -/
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
    have hne : p 1 ≠ 0 ∨ p 2 ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at hwp
      simp at hwp
    have hw0 : w 0 = 0 := by
      rcases hne with h | h
      · have : (4 * I * p 1 ^ 3) * w 0 = 0 := by linear_combination -c01
        simpa [I_ne_zero, h] using this
      · have : (4 * I * p 2 ^ 3) * w 0 = 0 := by linear_combination c02
        simpa [I_ne_zero, h] using this
    have hx : ∀ x : ℂ, polar p ![x, p 2 ^ 3, p 1 ^ 3] = 0 := fun x =>
      (H _ (by
        rw [dot3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hw0]
        have : 4 * I * (w 2 * p 1 ^ 3 + w 1 * p 2 ^ 3) = 0 := by linear_combination c12
        have := (mul_eq_zero.mp this).resolve_left (by simp [I_ne_zero])
        linear_combination this)).1
    have h0 := hx 0
    have h1 := hx 1
    simp only [polar, hp0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1
    linear_combination (h0 - h1) / 4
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
    · have : 16 * p 0 ^ 3 * w 1 = 0 := by linear_combination c01
      simpa [hp0] using this
    · have : 16 * p 0 ^ 3 * w 2 = 0 := by linear_combination c02
      simpa [hp0] using this

/-- Conjugating a `G`-preserving homology by a `G`-scaling matrix gives a `G`-preserving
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

/-- The homologies with centre `(0 : ζ : 1)`, `ζ⁴ = −1`. -/
theorem zeta_homology {ζ : ℂ} (hζ : ζ ^ 4 = -1) :
    (![0, -ζ ^ 3 / 2, 1 / 2] : Fin 3 → ℂ) ⬝ᵥ ![0, ζ, 1] = 1 ∧
      ∀ y : Fin 3 → ℂ,
        Gq (y - (2 * ((![0, -ζ ^ 3 / 2, 1 / 2] : Fin 3 → ℂ) ⬝ᵥ y)) • ![0, ζ, 1]) = Gq y := by
  refine ⟨?_, fun y => ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
    linear_combination (-1 / 2 : ℂ) * hζ
  · simp only [Gq, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have e0 : y 0 - 2 * (0 * y 0 + -ζ ^ 3 / 2 * y 1 + 1 / 2 * y 2) * 0 = y 0 := by ring
    have e1 : y 1 - 2 * (0 * y 0 + -ζ ^ 3 / 2 * y 1 + 1 / 2 * y 2) * ζ = -ζ * y 2 := by
      linear_combination y 1 * hζ
    have e2 : y 2 - 2 * (0 * y 0 + -ζ ^ 3 / 2 * y 1 + 1 / 2 * y 2) * 1 = ζ ^ 3 * y 1 := by ring
    rw [e0, e1, e2]
    linear_combination (4 * y 0 ^ 2 * y 1 * y 2 + I * y 2 ^ 4 - I * y 1 ^ 4 * (ζ ^ 8 - ζ ^ 4 + 1)) * hζ

/-- **The first column**: a `G`-scaling invertible matrix fixes `(1 : 0 : 0)` and preserves the
line `X = 0`. -/
theorem col_structure (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * Gq v) :
    A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 0 1 = 0 ∧ A 0 2 = 0 := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have mv : ∀ v : Fin 3 → ℂ, ∀ i, (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 :=
    fun v i => by simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hdet := Matrix.det_fin_three A
  -- the centre of the conjugate of `δ`
  obtain ⟨hwp, hM⟩ := conj_homology A hU c hG _ _ delta_homology.1 delta_homology.2
  have hc := isCenter_of_homology hwp hM
  simp only [IsCenter, mv] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_zero, add_zero] at hc
  -- the conjugates of the homologies with centres `(0 : ζ : 1)`
  have hZ : ∀ ζ : ℂ, ζ ^ 4 = -1 →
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
  obtain ⟨ε, hε⟩ := IsAlgClosed.exists_pow_nat_eq (I : ℂ) (by norm_num : 0 < 2)
  have hε0 : ε ≠ 0 := by
    rintro rfl
    exact I_ne_zero (by rw [← hε]; ring)
  have hε4 : ε ^ 4 = -1 := by rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, hε, I_sq]
  have hz1 := hZ ε hε4
  have hz2 := hZ (-ε) (by rw [neg_pow, hε4]; norm_num)
  have hz3 := hZ (I * ε) (by rw [mul_pow, hε4, I_pow_four]; ring)
  have n12 : ε - -ε ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; simp [hε0]
  have n13 : ε - I * ε ≠ 0 := by
    rw [show ε - I * ε = (1 - I) * ε by ring]
    refine mul_ne_zero ?_ hε0
    intro h; have := congrArg Complex.im h; simp at this
  have n23 : -ε - I * ε ≠ 0 := by
    rw [show -ε - I * ε = -(1 + I) * ε by ring]
    refine mul_ne_zero ?_ hε0
    intro h; have := congrArg Complex.im h; simp at this
  -- two equal-type conditions at distinct `ζ` kill the determinant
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
  · -- the axis of the conjugate is `X = 0`: the first row of `A⁻¹` is `(w₀, 0, 0)`
    have hAA : A⁻¹ * A = 1 := nonsing_inv_mul A hU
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

/-- The eight projective symmetries, `diag(1, b, b³)` (`b⁴ = 1`) and the antidiagonal blocks
`(0, e; −e³, 0)` (`e⁴ = −1`). -/
def Mat (z : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, z.1, z.2; 0, -z.2 ^ 3, z.1 ^ 3]

/-- The parameter set of the eight symmetries. -/
noncomputable def T8 : Finset (ℂ × ℂ) :=
  ((Polynomial.nthRoots 4 (1 : ℂ)).toFinset ×ˢ {0}) ∪
    ({0} ×ˢ (Polynomial.nthRoots 4 (-1 : ℂ)).toFinset)

theorem card_T8 : T8.card ≤ 8 := by
  classical
  unfold T8
  refine (Finset.card_union_le _ _).trans ?_
  simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul]
  have h1 := (Multiset.toFinset_card_le (Polynomial.nthRoots 4 (1 : ℂ))).trans
    (Polynomial.card_nthRoots 4 (1 : ℂ))
  have h2 := (Multiset.toFinset_card_le (Polynomial.nthRoots 4 (-1 : ℂ))).trans
    (Polynomial.card_nthRoots 4 (-1 : ℂ))
  omega

/-- **The projective stabilizer of `G`**: every invertible `A` with `G ∘ A = c · G` is
`A₀₀ · Mat z` for some `z ∈ T8`. -/
theorem stab_classify (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * Gq v) : ∃ z ∈ T8, A = A 0 0 • Mat z := by
  obtain ⟨h10, h20, h01, h02⟩ := col_structure A hA c hG
  have mv : ∀ v : Fin 3 → ℂ, Gq (A *ᵥ v) = 4 * (A 0 0 * v 0) ^ 4 -
      4 * (A 0 0 * v 0) ^ 2 * (A 1 1 * v 1 + A 1 2 * v 2) * (A 2 1 * v 1 + A 2 2 * v 2) +
      I * ((A 1 1 * v 1 + A 1 2 * v 2) ^ 4 - (A 2 1 * v 1 + A 2 2 * v 2) ^ 4) := fun v => by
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
  have hc : c = a ^ 4 := by linear_combination -e100 / 4
  subst hc
  have hI : I ≠ 0 := I_ne_zero
  have q10 : A 1 1 ^ 4 - A 2 1 ^ 4 = a ^ 4 := by
    have : I * (A 1 1 ^ 4 - A 2 1 ^ 4 - a ^ 4) = 0 := by linear_combination e010
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hI)
  have q01 : A 1 2 ^ 4 - A 2 2 ^ 4 = -a ^ 4 := by
    have : I * (A 1 2 ^ 4 - A 2 2 ^ 4 + a ^ 4) = 0 := by linear_combination e001
    linear_combination (mul_eq_zero.mp this).resolve_left hI
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have l10 : A 1 1 * A 2 1 = 0 := by
    have : a ^ 2 * (A 1 1 * A 2 1) = 0 := by linear_combination (-e110 + e010) / 4
    exact (mul_eq_zero.mp this).resolve_left ha2
  have l01 : A 1 2 * A 2 2 = 0 := by
    have : a ^ 2 * (A 1 2 * A 2 2) = 0 := by linear_combination (-e101 + e001) / 4
    exact (mul_eq_zero.mp this).resolve_left ha2
  have l11 : A 1 1 * A 2 2 + A 1 2 * A 2 1 = a ^ 2 := by
    have : a ^ 2 * (A 1 1 * A 2 2 + A 1 2 * A 2 1 - a ^ 2) = 0 := by
      linear_combination (-e111 + e011) / 4 - a ^ 2 * l10 - a ^ 2 * l01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2)
  rcases mul_eq_zero.mp l10 with h11 | h21
  · -- antidiagonal block
    have h12 : A 1 2 ≠ 0 := by
      intro h; apply ha2; rw [← l11, h11, h]; ring
    have h22 : A 2 2 = 0 := (mul_eq_zero.mp l01).resolve_left h12
    set e := A 1 2 / a with he_def
    have hA12 : A 1 2 = a * e := by rw [he_def]; field_simp
    have he0 : e ≠ 0 := by rintro h; rw [h, mul_zero] at hA12; exact h12 hA12
    have he : e ^ 4 = -1 := by
      have : a ^ 4 * (e ^ 4 + 1) = 0 := by
        rw [hA12, h22] at q01; linear_combination q01
      linear_combination (mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 ha)
    have e1 : e * A 2 1 = a := by
      have : a * (e * A 2 1 - a) = 0 := by
        rw [h11, hA12] at l11; linear_combination l11
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
    have h21 : A 2 1 = a * -e ^ 3 := by
      apply mul_left_cancel₀ he0
      rw [e1]; linear_combination a * he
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
        rw [hA11, h21] at q10; linear_combination q10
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

end Paper60.L24

#print axioms Paper60.L24.alg_main
#print axioms Paper60.L24.isCenter_of_homology
#print axioms Paper60.L24.stab_classify
