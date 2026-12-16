import Paper60.OpusBases.X54.Dichotomy

/-! # Automorphisms of a curve on a smooth quadric

Let `F` be a field over `ℂ`, `w` transcendental, `t ∈ F` with `1, t, t²` independent over `ℂ(w)`
(hypothesis `hCL`), and let `σ` act on the coordinates `(1, t, w, tw)` of the quadric
`y₀y₃ = y₁y₂` by a matrix `A`: `σ(t) = λ₁/λ₀`, `σ(w) = λ₂/λ₀`, `λ₀λ₃ = λ₁λ₂`. Then either
`σ(t)` is a Möbius function of `w` (the rulings are exchanged), or `σ` acts on `w` and on `t` by
Möbius maps with constant coefficients (`segre`). Unlike `X54.ruling` this uses no equation of the
curve. -/

namespace Paper60.OpusBases.Genus4

open Polynomial Paper60.OpusBases.X54
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

/-- From `p·y = x·q` for linear forms over a transcendental, with `p, q` independent:
`x = κp` and `y = κq`. -/
theorem lin_proportional {w : F} (hw : Transcendental ℂ w) {p0 p1 q0 q1 x0 x1 y0 y1 : ℂ}
    (hD : p0 * q1 - p1 * q0 ≠ 0)
    (h : (ι p0 + ι p1 * w) * (ι y0 + ι y1 * w) = (ι x0 + ι x1 * w) * (ι q0 + ι q1 * w)) :
    ∃ κ : ℂ, ι x0 + ι x1 * w = ι κ * (ι p0 + ι p1 * w) ∧
      ι y0 + ι y1 * w = ι κ * (ι q0 + ι q1 * w) := by
  obtain ⟨k0, k1, k2⟩ := lin_prod_coeffs hw h
  have hp : p0 ≠ 0 ∨ p1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hD (by rw [hc.1, hc.2]; ring)
  obtain ⟨κ, hκ0, hκ1⟩ := proportional hD k0 k1 k2 hp
  refine ⟨κ, by rw [hκ0, hκ1, map_mul, map_mul]; ring, ?_⟩
  -- `p·y = κ p·q`, so `y = κ q`
  have hy0 : p0 * y0 = κ * p0 * q0 := by linear_combination k0 + q0 * hκ0
  have hy2 : p1 * y1 = κ * p1 * q1 := by linear_combination k2 + q1 * hκ1
  have hy1 : p0 * y1 + p1 * y0 = κ * (p0 * q1 + p1 * q0) := by
    linear_combination k1 + q1 * hκ0 + q0 * hκ1
  have e0 : y0 = κ * q0 ∧ y1 = κ * q1 := by
    rcases hp with hp | hp
    · have a0 : y0 = κ * q0 := mul_left_cancel₀ hp (by linear_combination hy0)
      refine ⟨a0, mul_left_cancel₀ hp ?_⟩
      linear_combination hy1 - p1 * a0
    · have a1 : y1 = κ * q1 := mul_left_cancel₀ hp (by linear_combination hy2)
      refine ⟨mul_left_cancel₀ hp ?_, a1⟩
      linear_combination hy1 - p0 * a1
  rw [e0.1, e0.2, map_mul, map_mul]
  ring

variable {t w : F} (hw : Transcendental ℂ w)
  (hCL : ∀ {c₀ c₁ c₂ : F}, c₀ ∈ ℂ⟮w⟯ → c₁ ∈ ℂ⟮w⟯ → c₂ ∈ ℂ⟮w⟯ →
    c₀ + c₁ * t + c₂ * t ^ 2 = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
include hw hCL

set_option maxHeartbeats 1000000 in
/-- **Automorphisms preserve or exchange the rulings.** -/
theorem segre (σ : F ≃ₐ[ℂ] F) (A : Matrix (Fin 4) (Fin 4) ℂ) (h0 : ell (A 0) t w ≠ 0)
    (hσt : σ t * ell (A 0) t w = ell (A 1) t w) (hσw : σ w * ell (A 0) t w = ell (A 2) t w)
    (hq : ell (A 0) t w * ell (A 3) t w = ell (A 1) t w * ell (A 2) t w) :
    (∃ a b c d : ℂ, ι c * w + ι d ≠ 0 ∧ σ t * (ι c * w + ι d) = ι a * w + ι b) ∨
    (∃ a b c d a' b' c' d' : ℂ, ι c * w + ι d ≠ 0 ∧ σ w * (ι c * w + ι d) = ι a * w + ι b ∧
      ι c' * t + ι d' ≠ 0 ∧ σ t * (ι c' * t + ι d') = ι a' * t + ι b') := by
  set g : Fin 4 → F := fun i ↦ ι (A i 0) + ι (A i 2) * w with hg
  set e : Fin 4 → F := fun i ↦ ι (A i 1) + ι (A i 3) * w with he
  have hl : ∀ i, ell (A i) t w = g i + e i * t := fun i ↦ by simp only [ell, hg, he]; ring
  have gm : ∀ i, g i ∈ ℂ⟮w⟯ := fun i ↦ mem_of_lin _ _
  have em : ∀ i, e i ∈ ℂ⟮w⟯ := fun i ↦ mem_of_lin _ _
  simp only [hl] at h0 hσt hσw hq
  obtain ⟨Q0, Q1, Q2⟩ := hCL
    (c₀ := g 0 * g 3 - g 1 * g 2) (c₁ := g 0 * e 3 + e 0 * g 3 - g 1 * e 2 - e 1 * g 2)
    (c₂ := e 0 * e 3 - e 1 * e 2)
    (sub_mem (mul_mem (gm 0) (gm 3)) (mul_mem (gm 1) (gm 2)))
    (sub_mem (sub_mem (add_mem (mul_mem (gm 0) (em 3)) (mul_mem (em 0) (gm 3)))
      (mul_mem (gm 1) (em 2))) (mul_mem (em 1) (gm 2)))
    (sub_mem (mul_mem (em 0) (em 3)) (mul_mem (em 1) (em 2))) (by linear_combination hq)
  have hD : (g 2 * e 0 - g 0 * e 2) * (g 1 * e 0 - g 0 * e 1) = 0 := by
    linear_combination (-(e 0) ^ 2) * Q0 + (g 0 * e 0) * Q1 + (-(g 0) ^ 2) * Q2
  rcases mul_eq_zero.mp hD with hP | hS
  swap
  · -- exchanged: `σ t ∈ ℂ(w)`
    left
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
  -- preserved: Möbius on both rulings
  right
  set m := σ w with hmdef
  have hmg : m * g 0 = g 2 := by
    have : (m * g 0 - g 2) * (g 0 + e 0 * t) = 0 := by linear_combination g 0 * hσw - t * hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hme : m * e 0 = e 2 := by
    have : (m * e 0 - e 2) * (g 0 + e 0 * t) = 0 := by linear_combination e 0 * hσw + hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hm3 : m * g 1 = g 3 ∧ m * e 1 = e 3 := by
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      have a1 : m * e 1 = e 3 := by
        apply mul_left_cancel₀ he0
        linear_combination -Q2 + e 1 * hme
      refine ⟨mul_left_cancel₀ he0 ?_, a1⟩
      linear_combination -Q1 + g 1 * hme + e 3 * hg0 + e 1 * hmg - e 1 * m * hg0
    · have a0 : m * g 1 = g 3 := by
        apply mul_left_cancel₀ hg0
        linear_combination -Q0 + g 1 * hmg
      refine ⟨a0, ?_⟩
      by_cases he0 : e 0 = 0
      · apply mul_left_cancel₀ hg0
        linear_combination -Q1 + g 3 * he0 + g 1 * hme - g 1 * m * he0 + e 1 * hmg
      · apply mul_left_cancel₀ he0
        linear_combination -Q2 + e 1 * hme
  -- the Möbius map on `w`
  obtain ⟨a, b, c, d, hP0, hm⟩ :
      ∃ a b c d : ℂ, ι c * w + ι d ≠ 0 ∧ m * (ι c * w + ι d) = ι a * w + ι b := by
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee2 : ι (A 2 3) * w + ι (A 2 1) = e 2 := by simp only [he]; ring
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg2 : ι (A 2 2) * w + ι (A 2 0) = g 2 := by simp only [hg]; ring
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      exact ⟨A 2 3, A 2 1, A 0 3, A 0 1, by rw [ee0]; exact he0, by rw [ee0, ee2]; exact hme⟩
    · exact ⟨A 2 2, A 2 0, A 0 2, A 0 0, by rw [eg0]; exact hg0, by rw [eg0, eg2]; exact hmg⟩
  have hdet := det_ne hw σ a b c d hP0 hm
  have hDq : d * a - c * b ≠ 0 := fun h ↦ hdet (by linear_combination h)
  -- each pair `(x, m x)` is proportional to `(p, q)` with `p = cw + d`, `q = aw + b`
  have prop (x0 x1 y0 y1 : ℂ) (hxy : m * (ι x0 + ι x1 * w) = ι y0 + ι y1 * w) :
      ∃ κ : ℂ, ι x0 + ι x1 * w = ι κ * (ι d + ι c * w) := by
    have h' : (ι d + ι c * w) * (ι y0 + ι y1 * w) = (ι x0 + ι x1 * w) * (ι b + ι a * w) := by
      rw [← hxy]
      linear_combination (ι x0 + ι x1 * w) * hm
    obtain ⟨κ, hκ, -⟩ := lin_proportional hw hDq h'
    exact ⟨κ, hκ⟩
  obtain ⟨k0, hk0⟩ := prop _ _ _ _ hmg
  obtain ⟨l0, hl0⟩ := prop _ _ _ _ hme
  obtain ⟨k1, hk1⟩ := prop _ _ _ _ hm3.1
  obtain ⟨l1, hl1⟩ := prop _ _ _ _ hm3.2
  have hp : ι d + ι c * w ≠ 0 := by
    rw [show ι d + ι c * w = ι c * w + ι d by ring]; exact hP0
  -- `λ₀ = p (k₀ + l₀ t)`, `λ₁ = p (k₁ + l₁ t)`
  have hla0 : g 0 + e 0 * t = (ι d + ι c * w) * (ι k0 + ι l0 * t) := by
    rw [show g 0 = ι (A 0 0) + ι (A 0 2) * w from rfl, show e 0 = ι (A 0 1) + ι (A 0 3) * w from rfl,
      hk0, hl0]; ring
  have hla1 : g 1 + e 1 * t = (ι d + ι c * w) * (ι k1 + ι l1 * t) := by
    rw [show g 1 = ι (A 1 0) + ι (A 1 2) * w from rfl, show e 1 = ι (A 1 1) + ι (A 1 3) * w from rfl,
      hk1, hl1]; ring
  refine ⟨a, b, c, d, l1, k1, l0, k0, hP0, hm, ?_, ?_⟩
  · intro h
    apply h0
    rw [hla0, show ι k0 + ι l0 * t = ι l0 * t + ι k0 by ring, h, mul_zero]
  · apply mul_left_cancel₀ hp
    have := hσt
    rw [hla0, hla1] at this
    linear_combination this

end

end Paper60.OpusBases.Genus4

#print axioms Paper60.OpusBases.Genus4.segre
