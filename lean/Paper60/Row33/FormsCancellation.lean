import Paper60.Row33.Net

/-! # Cancellation of the common factor at the cusps

Write `u,v` for the two extra coordinates. Two quadrics express both
`B = 2uv + v²` and `C = u² - 3v²` as polynomials in the first three.
Completing the square gives an identity whose right side tends to zero.
This argument applies even before boundedness of the quotients is known.
-/

namespace Paper60.Row33

open Filter
open scoped Topology

theorem quadrics_scale {v : Fin 5 → ℂ} (h : quadrics v) (c : ℂ) :
    quadrics (fun i => v i * c) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination c ^ 2 * h.1
  · linear_combination c ^ 2 * h.2.1
  · linear_combination c ^ 2 * h.2.2

private theorem tends_to_zero_of_sq {α : Type*} {l : Filter α} {f : α → ℂ}
    (h : Tendsto (fun x => f x ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ 2) (by positivity)] with x hx
  rw [dist_zero_right, norm_pow] at hx
  rw [dist_zero_right]
  nlinarith [norm_nonneg (f x)]

private theorem eliminate {α : Type*} {l : Filter α} {u v : α → ℂ}
    (hB : Tendsto (fun x => 2 * u x * v x + v x ^ 2) l (𝓝 0))
    (hC : Tendsto (fun x => u x ^ 2 - 3 * v x ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0) ∧ Tendsto v l (𝓝 0) := by
  let B := fun x => 2 * u x * v x + v x ^ 2
  let C := fun x => u x ^ 2 - 3 * v x ^ 2
  let E := fun x => B x + 2 * C x
  have he : Tendsto E l (𝓝 0) := by simpa using hB.add (hC.const_mul 2)
  have ht : Tendsto (fun x => 11 * v x ^ 2 + E x) l (𝓝 0) := by
    apply tends_to_zero_of_sq
    have hi (x : α) : (11 * v x ^ 2 + E x) ^ 2 = E x ^ 2 + 11 * B x ^ 2 := by
      unfold E B C
      ring
    simp_rw [hi]
    simpa [B] using (he.pow 2).add ((hB.pow 2).const_mul 11)
  have hv : Tendsto (fun x => v x ^ 2) l (𝓝 0) := by
    simpa using (ht.sub he).div_const 11
  refine ⟨tends_to_zero_of_sq ?_, tends_to_zero_of_sq hv⟩
  simpa using hC.add (hv.const_mul 3)

/-- Cusp vanishing of the first three coordinates forces vanishing of all five. -/
theorem tendsto_of_quadrics {α : Type*} {l : Filter α} {x : Fin 5 → α → ℂ}
    (h : ∀ a, quadrics (fun i => x i a))
    (h₀ : Tendsto (x 0) l (𝓝 0)) (h₁ : Tendsto (x 1) l (𝓝 0))
    (h₂ : Tendsto (x 2) l (𝓝 0)) (i : Fin 5) : Tendsto (x i) l (𝓝 0) := by
  have hB : Tendsto (fun a => 2 * x 3 a * x 4 a + x 4 a ^ 2) l (𝓝 0) := by
    have he (a : α) : 2 * x 3 a * x 4 a + x 4 a ^ 2 =
        2 * x 0 a * x 2 a + 4 * x 1 a * x 2 a + 3 * x 2 a ^ 2 := by
      linear_combination -(h a).2.1
    simp_rw [he]
    simpa using (((h₀.const_mul 2).mul h₂).add ((h₁.const_mul 4).mul h₂)).add
      ((h₂.pow 2).const_mul 3)
  have hC : Tendsto (fun a => x 3 a ^ 2 - 3 * x 4 a ^ 2) l (𝓝 0) := by
    have he (a : α) : x 3 a ^ 2 - 3 * x 4 a ^ 2 =
        x 0 a ^ 2 + 4 * x 0 a * x 1 a - 12 * x 1 a * x 2 a - 9 * x 2 a ^ 2 +
          5 * (2 * x 3 a * x 4 a + x 4 a ^ 2) := by
      linear_combination -(h a).1
    simp_rw [he]
    simpa using ((((h₀.pow 2).add ((h₀.const_mul 4).mul h₁)).sub
      ((h₁.const_mul 12).mul h₂)).sub ((h₂.pow 2).const_mul 9)).add (hB.const_mul 5)
  obtain ⟨h₃, h₄⟩ := eliminate hB hC
  fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄

end Paper60.Row33
