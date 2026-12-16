import Paper60.OpusBases.X54.Ruling

/-! # Every automorphism preserves or exchanges the rulings

Continuation of `X54.Ruling`: the dichotomy `ruling` for an automorphism acting projectively on
the coordinates `(1, t, w, tw)`, and the description of the exchanging case (`adjoin_eq`). -/

namespace Paper60.OpusBases.X54

open Polynomial Paper60.OpusFour.Mobius
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

/-- The coordinate `A₀ + A₁ t + A₂ w + A₃ tw`. -/
def ell (v : Fin 4 → ℂ) (t w : F) : F := ι (v 0) + ι (v 1) * t + ι (v 2) * w + ι (v 3) * (t * w)

/-- Coefficients of a product of two linear polynomials in a transcendental. -/
theorem lin_prod_coeffs {w : F} (hw : Transcendental ℂ w) {p0 p1 q0 q1 x0 x1 y0 y1 : ℂ}
    (h : (ι p0 + ι p1 * w) * (ι y0 + ι y1 * w) = (ι x0 + ι x1 * w) * (ι q0 + ι q1 * w)) :
    p0 * y0 - x0 * q0 = 0 ∧ p0 * y1 + p1 * y0 - x0 * q1 - x1 * q0 = 0 ∧ p1 * y1 - x1 * q1 = 0 := by
  have hP : (C (p0 * y0 - x0 * q0) + C (p0 * y1 + p1 * y0 - x0 * q1 - x1 * q0) * X +
      C (p1 * y1 - x1 * q1) * X ^ 2 : ℂ[X]) = 0 := by
    apply (transcendental_iff.mp hw)
    simp only [map_add, map_mul, map_sub, map_pow, aeval_C, aeval_X]
    linear_combination h
  have c0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hP
  have c1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hP
  have c2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hP
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at c0 c1 c2
  norm_num at c0 c1 c2
  exact ⟨c0, c1, c2⟩

/-- **Proportionality**: if `p y = x q` for linear `p, q, x, y` with `p, q` independent, then
`x ∝ p`. -/
theorem proportional {p0 p1 q0 q1 x0 x1 y0 y1 : ℂ} (hD : p0 * q1 - p1 * q0 ≠ 0)
    (h0 : p0 * y0 - x0 * q0 = 0) (h1 : p0 * y1 + p1 * y0 - x0 * q1 - x1 * q0 = 0)
    (h2 : p1 * y1 - x1 * q1 = 0) (hp : p0 ≠ 0 ∨ p1 ≠ 0) :
    ∃ κ : ℂ, x0 = κ * p0 ∧ x1 = κ * p1 := by
  have h : (p0 * q1 - p1 * q0) * (p0 * x1 - p1 * x0) = 0 := by
    linear_combination (-p1 ^ 2) * h0 + (p0 * p1) * h1 + (-p0 ^ 2) * h2
  have h' := (mul_eq_zero.mp h).resolve_left hD
  rcases hp with hp | hp
  · refine ⟨x0 / p0, by field_simp, ?_⟩
    field_simp
    linear_combination h'
  · refine ⟨x1 / p1, ?_, by field_simp⟩
    field_simp
    linear_combination -h'

theorem three_ne : (3 : F) ≠ 0 := by
  have := (map_ne_zero (algebraMap ℂ F)).mpr (three_ne_zero : (3 : ℂ) ≠ 0)
  rwa [map_ofNat] at this

theorem cube_sub_eight_ne {w : F} (hw : Transcendental ℂ w) : w ^ 3 - 8 ≠ 0 := by
  have := cube_sub_ne hw 8
  rwa [map_ofNat] at this

theorem cube_add_one_ne {w : F} (hw : Transcendental ℂ w) : w ^ 3 + 1 ≠ 0 := by
  have := cube_add_ne hw 1
  rwa [map_one] at this

theorem mem_of_lin' {K : IntermediateField ℂ F} {w : F} (hw : w ∈ K) {a b : ℂ} :
    ι a * w + ι b ∈ K :=
  add_mem (mul_mem (K.algebraMap_mem a) hw) (K.algebraMap_mem b)

theorem lin_ne_zero {w : F} {a b : ℂ} (h : ι a + ι b * w ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  apply h
  simp [hc.1, hc.2]

variable {t w : F} (hw : Transcendental ℂ w) (hcurve : t ^ 3 * (w ^ 3 - 8) + w ^ 3 + 1 = 0)
include hw hcurve

set_option maxHeartbeats 1000000 in
/-- **The dichotomy.** -/
theorem ruling (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1)
    (σ : F ≃ₐ[ℂ] F) (A : Matrix (Fin 4) (Fin 4) ℂ) (h0 : ell (A 0) t w ≠ 0)
    (hσt : σ t * ell (A 0) t w = ell (A 1) t w) (hσw : σ w * ell (A 0) t w = ell (A 2) t w)
    (hq : ell (A 0) t w * ell (A 3) t w = ell (A 1) t w * ell (A 2) t w) :
    MobAct w hw R σ ∨
      ∃ a b c d : ℂ, ι c * w + ι d ≠ 0 ∧ σ t * (ι c * w + ι d) = ι a * w + ι b := by
  set g : Fin 4 → F := fun i ↦ ι (A i 0) + ι (A i 2) * w with hg
  set e : Fin 4 → F := fun i ↦ ι (A i 1) + ι (A i 3) * w with he
  have hl : ∀ i, ell (A i) t w = g i + e i * t := fun i ↦ by simp only [ell, hg, he]; ring
  have gm : ∀ i, g i ∈ ℂ⟮w⟯ := fun i ↦ mem_of_lin _ _
  have em : ∀ i, e i ∈ ℂ⟮w⟯ := fun i ↦ mem_of_lin _ _
  simp only [hl] at h0 hσt hσw hq
  have ht0 : t ≠ 0 := fun h ↦ t_not_mem hw hcurve (h ▸ zero_mem _)
  -- the quadric over `ℂ(w)`
  obtain ⟨Q0, Q1, Q2⟩ := coeffs hw hcurve
    (c₀ := g 0 * g 3 - g 1 * g 2) (c₁ := g 0 * e 3 + e 0 * g 3 - g 1 * e 2 - e 1 * g 2)
    (c₂ := e 0 * e 3 - e 1 * e 2)
    (sub_mem (mul_mem (gm 0) (gm 3)) (mul_mem (gm 1) (gm 2)))
    (sub_mem (sub_mem (add_mem (mul_mem (gm 0) (em 3)) (mul_mem (em 0) (gm 3)))
      (mul_mem (gm 1) (em 2))) (mul_mem (em 1) (gm 2)))
    (sub_mem (mul_mem (em 0) (em 3)) (mul_mem (em 1) (em 2))) (by linear_combination hq)
  have hD : (g 2 * e 0 - g 0 * e 2) * (g 1 * e 0 - g 0 * e 1) = 0 := by
    linear_combination (-(e 0) ^ 2) * Q0 + (g 0 * e 0) * Q1 + (-(g 0) ^ 2) * Q2
  by_cases hS : g 1 * e 0 - g 0 * e 1 = 0
  · -- `σ t ∈ ℂ(w)`
    right
    have hsg : (σ t * g 0 - g 1) * (g 0 + e 0 * t) = 0 := by
      linear_combination g 0 * hσt - t * hS
    have hse : (σ t * e 0 - e 1) * (g 0 + e 0 * t) = 0 := by
      linear_combination e 0 * hσt + hS
    have hsg' := sub_eq_zero.mp ((mul_eq_zero.mp hsg).resolve_right h0)
    have hse' := sub_eq_zero.mp ((mul_eq_zero.mp hse).resolve_right h0)
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee1 : ι (A 1 3) * w + ι (A 1 1) = e 1 := by simp only [he]; ring
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg1 : ι (A 1 2) * w + ι (A 1 0) = g 1 := by simp only [hg]; ring
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      exact ⟨A 1 3, A 1 1, A 0 3, A 0 1, by rw [ee0]; exact he0, by rw [ee0, ee1]; exact hse'⟩
    · exact ⟨A 1 2, A 1 0, A 0 2, A 0 0, by rw [eg0]; exact hg0, by rw [eg0, eg1]; exact hsg'⟩
  -- `σ` preserves the ruling `w`
  left
  have hP : g 2 * e 0 - g 0 * e 2 = 0 := (mul_eq_zero.mp hD).resolve_right hS
  set m := σ w with hmdef
  set s := σ t with hsdef
  have hmg : m * g 0 = g 2 := by
    have : (m * g 0 - g 2) * (g 0 + e 0 * t) = 0 := by linear_combination g 0 * hσw - t * hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hme : m * e 0 = e 2 := by
    have : (m * e 0 - e 2) * (g 0 + e 0 * t) = 0 := by linear_combination e 0 * hσw + hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hm_mem : m ∈ ℂ⟮w⟯ := by
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      rw [show m = e 2 / e 0 by rw [← hme, mul_div_cancel_right₀ _ he0]]
      exact div_mem (em 2) (em 0)
    · rw [show m = g 2 / g 0 by rw [← hmg, mul_div_cancel_right₀ _ hg0]]
      exact div_mem (gm 2) (gm 0)
  -- the curve, transported
  have hσc : s ^ 3 * (m ^ 3 - 8) + m ^ 3 + 1 = 0 := by
    have := congrArg σ hcurve
    simpa only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_one, map_zero] using this
  have hm8 : m ^ 3 - 8 ≠ 0 := by
    have : σ (w ^ 3 - 8) ≠ 0 := (map_ne_zero σ).mpr (cube_sub_eight_ne hw)
    rwa [map_sub, map_pow, map_ofNat] at this
  have hm1 : m ^ 3 + 1 ≠ 0 := by
    have : σ (w ^ 3 + 1) ≠ 0 := (map_ne_zero σ).mpr (cube_add_one_ne hw)
    rwa [map_add, map_pow, map_one] at this
  set R' := T3 m with hR'def
  have hR'mem : R' ∈ ℂ⟮w⟯ := by
    rw [hR'def, T3]
    exact div_mem (neg_mem (add_mem (pow_mem hm_mem 3) (one_mem _)))
      (sub_mem (pow_mem hm_mem 3) (eight_mem w))
  have hR'0 : R' ≠ 0 := by
    rw [hR'def, T3]
    exact div_ne_zero (neg_ne_zero.mpr hm1) hm8
  have hR' : R' * (m ^ 3 - 8) = -(m ^ 3 + 1) := by rw [hR'def, T3, div_mul_cancel₀ _ hm8]
  have hs3 : s ^ 3 = R' := by
    rw [hR'def, T3, eq_div_iff hm8]
    linear_combination hσc
  set T := T3 w with hTdef
  have hw8 : w ^ 3 - 8 ≠ 0 := cube_sub_eight_ne hw
  have hT : T * (w ^ 3 - 8) = -(w ^ 3 + 1) := by rw [hTdef, T3, div_mul_cancel₀ _ hw8]
  have htT : t ^ 3 = T := t_cube hcurve hw
  have hcube : (g 1 + e 1 * t) ^ 3 = R' * (g 0 + e 0 * t) ^ 3 := by
    rw [← hσt, mul_pow, hs3]
  obtain ⟨E0, E1, E2⟩ := coeffs hw hcurve
    (c₀ := g 1 ^ 3 + e 1 ^ 3 * T - R' * (g 0 ^ 3 + e 0 ^ 3 * T))
    (c₁ := 3 * (g 1 ^ 2 * e 1 - R' * g 0 ^ 2 * e 0))
    (c₂ := 3 * (g 1 * e 1 ^ 2 - R' * g 0 * e 0 ^ 2))
    (sub_mem (add_mem (pow_mem (gm 1) 3) (mul_mem (pow_mem (em 1) 3) (T3_mem w)))
      (mul_mem hR'mem (add_mem (pow_mem (gm 0) 3) (mul_mem (pow_mem (em 0) 3) (T3_mem w)))))
    (mul_mem (by simp)
      (sub_mem (mul_mem (pow_mem (gm 1) 2) (em 1))
        (mul_mem (mul_mem hR'mem (pow_mem (gm 0) 2)) (em 0))))
    (mul_mem (by simp)
      (sub_mem (mul_mem (gm 1) (pow_mem (em 1) 2))
        (mul_mem (mul_mem hR'mem (gm 0)) (pow_mem (em 0) 2))))
    (by linear_combination hcube - (e 1 ^ 3 - R' * e 0 ^ 3) * htT)
  replace E1 := (mul_eq_zero.mp E1).resolve_left three_ne
  replace E2 := (mul_eq_zero.mp E2).resolve_left three_ne
  have hge1 : g 1 * e 1 = 0 := by
    have : g 1 * e 1 * (g 1 * e 0 - g 0 * e 1) = 0 := by
      linear_combination e 0 * E1 - g 0 * E2
    exact (mul_eq_zero.mp this).resolve_right hS
  have hge0 : g 0 * e 0 = 0 := by
    have : R' * (g 0 * e 0) * (g 1 * e 0 - g 0 * e 1) = 0 := by
      linear_combination e 1 * E1 - g 1 * E2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hS)).resolve_left hR'0
  rcases mul_eq_zero.mp hge1 with hg1 | he1 <;> rcases mul_eq_zero.mp hge0 with hg0 | he0
  · exact absurd (by rw [hg1, hg0]; ring) hS
  · -- `σ t = κ t`
    have hg0 : g 0 ≠ 0 := fun h ↦ hS (by rw [hg1, h]; ring)
    have he1 : e 1 ≠ 0 := fun h ↦ hS (by rw [hg1, h]; ring)
    have hQ1 : g 0 * e 3 = e 1 * g 2 := by
      have := Q1; rw [he0, hg1] at this; linear_combination this
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg2 : ι (A 2 2) * w + ι (A 2 0) = g 2 := by simp only [hg]; ring
    have hdet := det_ne hw σ (A 2 2) (A 2 0) (A 0 2) (A 0 0)
      (by rw [eg0]; exact hg0) (by rw [eg0, eg2]; exact hmg)
    obtain ⟨k0, k1, k2⟩ := lin_prod_coeffs hw (p0 := A 0 0) (p1 := A 0 2) (y0 := A 3 1)
      (y1 := A 3 3) (x0 := A 1 1) (x1 := A 1 3) (q0 := A 2 0) (q1 := A 2 2) hQ1
    obtain ⟨κ, hκ0, hκ1⟩ := proportional (fun h ↦ hdet (by linear_combination h)) k0 k1 k2
      (lin_ne_zero (w := w) hg0)
    have hek : e 1 = ι κ * g 0 := by simp only [he, hg, hκ0, hκ1, map_mul]; ring
    have hκ : κ ≠ 0 := by rintro rfl; apply he1; rw [hek]; simp
    have hκT : ι κ ^ 3 * T = R' := by
      have := E0
      rw [hg1, he0, hek] at this
      have h3 : g 0 ^ 3 * (ι κ ^ 3 * T - R') = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hg0))
    apply mobAct_of hw R hR σ (A 2 2) (A 2 0) (A 0 2) (A 0 0) κ hκ
      (by rw [eg0]; exact hg0) (by rw [eg0, eg2]; exact hmg)
    left
    rw [eg0, eg2]
    have key : ι κ ^ 3 * (w ^ 3 + 1) * (g 2 ^ 3 - 8 * g 0 ^ 3) =
        (g 2 ^ 3 + g 0 ^ 3) * (w ^ 3 - 8) := by
      linear_combination (-(g 0) ^ 3 * (w ^ 3 - 8) * (m ^ 3 - 8)) * hκT +
        (g 0 ^ 3 * ι κ ^ 3 * (m ^ 3 - 8)) * hT + (-(g 0) ^ 3 * (w ^ 3 - 8)) * hR' +
        (-(g 2 ^ 2 + g 2 * m * g 0 + m ^ 2 * g 0 ^ 2) *
          (ι κ ^ 3 * (w ^ 3 + 1) - (w ^ 3 - 8))) * hmg
    exact key
  · -- `σ t = κ / t`
    have he0 : e 0 ≠ 0 := fun h ↦ hS (by rw [he1, h]; ring)
    have hg1 : g 1 ≠ 0 := fun h ↦ hS (by rw [hg0, h]; ring)
    have hQ1 : e 0 * g 3 = g 1 * e 2 := by
      have := Q1; rw [hg0, he1] at this; linear_combination this
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee2 : ι (A 2 3) * w + ι (A 2 1) = e 2 := by simp only [he]; ring
    have hdet := det_ne hw σ (A 2 3) (A 2 1) (A 0 3) (A 0 1)
      (by rw [ee0]; exact he0) (by rw [ee0, ee2]; exact hme)
    obtain ⟨k0, k1, k2⟩ := lin_prod_coeffs hw (p0 := A 0 1) (p1 := A 0 3) (y0 := A 3 0)
      (y1 := A 3 2) (x0 := A 1 0) (x1 := A 1 2) (q0 := A 2 1) (q1 := A 2 3) hQ1
    obtain ⟨κ, hκ0, hκ1⟩ := proportional (fun h ↦ hdet (by linear_combination h)) k0 k1 k2
      (lin_ne_zero (w := w) he0)
    have hgk : g 1 = ι κ * e 0 := by simp only [he, hg, hκ0, hκ1, map_mul]; ring
    have hκ : κ ≠ 0 := by rintro rfl; apply hg1; rw [hgk]; simp
    have hκT : ι κ ^ 3 = R' * T := by
      have := E0
      rw [he1, hg0, hgk] at this
      have h3 : e 0 ^ 3 * (ι κ ^ 3 - R' * T) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 he0))
    apply mobAct_of hw R hR σ (A 2 3) (A 2 1) (A 0 3) (A 0 1) κ hκ
      (by rw [ee0]; exact he0) (by rw [ee0, ee2]; exact hme)
    right
    rw [ee0, ee2]
    have key : ι κ ^ 3 * (e 2 ^ 3 - 8 * e 0 ^ 3) * (w ^ 3 - 8) =
        (e 2 ^ 3 + e 0 ^ 3) * (w ^ 3 + 1) := by
      linear_combination (e 0 ^ 3 * (m ^ 3 - 8) * (w ^ 3 - 8)) * hκT +
        (e 0 ^ 3 * T * (w ^ 3 - 8)) * hR' + (-(e 0) ^ 3 * (m ^ 3 + 1)) * hT +
        (-(e 2 ^ 2 + e 2 * m * e 0 + m ^ 2 * e 0 ^ 2) *
          (ι κ ^ 3 * (w ^ 3 - 8) - (w ^ 3 + 1))) * hme
    exact key
  · exact absurd (by rw [he1, he0]; ring) hS

omit hw hcurve in
/-- In the exchanging case `σ` maps `ℂ(t)` onto `ℂ(w)`. -/
theorem adjoin_eq (σ : F ≃ₐ[ℂ] F) (hσt : Transcendental ℂ (σ t)) (a b c d : ℂ)
    (hP : ι c * w + ι d ≠ 0) (h : σ t * (ι c * w + ι d) = ι a * w + ι b) :
    ℂ⟮σ t⟯ = ℂ⟮w⟯ := by
  have hw' : w ∈ ℂ⟮w⟯ := IntermediateField.mem_adjoin_simple_self ℂ w
  have hs : σ t ∈ ℂ⟮w⟯ := by
    rw [show σ t = (ι a * w + ι b) / (ι c * w + ι d) by rw [← h, mul_div_cancel_right₀ _ hP]]
    exact div_mem (mem_of_lin' hw') (mem_of_lin' hw')
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr hs
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have hs' : σ t ∈ ℂ⟮σ t⟯ := IntermediateField.mem_adjoin_simple_self ℂ _
    have hden : ι c * σ t - ι a ≠ 0 := by
      intro h0
      have h1 : ι d * σ t - ι b = 0 := by
        have : (ι c * σ t - ι a) * w + (ι d * σ t - ι b) = 0 := by linear_combination h
        rwa [h0, zero_mul, zero_add] at this
      apply hσt
      by_cases hc : c = 0
      · have hd : d ≠ 0 := by rintro rfl; apply hP; simp [hc]
        rw [show σ t = ι (b / d) by
          rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hd)]; linear_combination h1]
        exact isAlgebraic_algebraMap _
      · rw [show σ t = ι (a / c) by
          rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hc)]; linear_combination h0]
        exact isAlgebraic_algebraMap _
    rw [show w = (ι b - ι d * σ t) / (ι c * σ t - ι a) by
      rw [eq_div_iff hden]; linear_combination h]
    exact div_mem (sub_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) hs'))
      (sub_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hs')
        (IntermediateField.algebraMap_mem _ _))

end

end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.ruling
#print axioms Paper60.OpusBases.X54.adjoin_eq
