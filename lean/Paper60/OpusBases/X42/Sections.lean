import Paper60.OpusBases.X42.Poles
import Paper60.OpusBases.X42.Complete

/-! # The canonical coordinates on the compact curve X₀(42)

`rᵢ = yᵢ / e₂` lie in the Riemann–Roch space of `poles`. They are linearly independent, as are
the twelve products in `pairs`. They satisfy the three quadrics, and `r₁ − r₂ = 6` because
`y₁ − y₂ = 6 e₂`. -/

namespace Paper60.OpusBases.X42
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open Row30 (quad)
open scoped UpperHalfPlane
noncomputable section

abbrev L42 := MeromorphicFunction Y

def r (i : Fin 5) : L42 := ratio (y i)

theorem r_mem (i : Fin 5) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 5) (τ : ℍ) :
    r i (pt τ) = ((y i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L42) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm G k →ₗ[ℂ] ℂ :=
    { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev _ = ev 0
  rw [map_sum, map_zero]
  simp only [map_smul, smul_eq_mul]
  have he (i : ι) (_ : i ∈ Finset.univ) :
      (c i • x i) (pt τ) = ((c i * (ev (m i) / d τ) : ℂ) : OnePoint ℂ) := by
    rw [Algebra.smul_def]
    exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (c i)) _) (hx i τ)
  have e := sum_apply_of_eq_coe he
  rw [hc] at e
  simpa [← mul_div_assoc, ← Finset.sum_div, hd, div_eq_zero_iff] using e.symm

theorem r_independent : LinearIndependent ℂ r :=
  lift_independence _ (sections_independent y_jets) r (fun τ => denom τ) denom_ne_zero r_apply

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 12 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ (products_independent y_jets) _ (fun τ => denom τ * denom τ)
    (fun τ => mul_ne_zero (denom_ne_zero τ) (denom_ne_zero τ))
  intro a τ
  have he := mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)
  rw [div_mul_div_comm] at he
  exact he

theorem quadrics_scale {v : Fin 5 → ℂ} (h : quadrics v) (c : ℂ) :
    quadrics (fun i => v i * c) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination c ^ 2 * h.1
  · linear_combination c ^ 2 * h.2.1
  · linear_combination c ^ 2 * h.2.2

private theorem at_point {x : Fin 5 → L42} {v : Fin 5 → ℂ} {p : Y}
    (hv : ∀ i, x i p = (v i : OnePoint ℂ)) (E : M5) :
    (quad E x) p = ((quad E v : ℂ) : OnePoint ℂ) := by
  unfold quad
  refine sum_apply_of_eq_coe fun i _ => sum_apply_of_eq_coe fun j _ => ?_
  rw [Algebra.smul_def]
  exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (E i j)) _)
    (mul_apply_of_eq_coe (hv i) (hv j))

theorem r_net (t : V3) : quad (net t) r = 0 := by
  apply MeromorphicFunction.ext
  apply congrFun ((quad (net t) r).continuous.ext_on dense_range_ofQuotient (0 : L42).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  let v (i : Fin 5) := y i τ / denom τ
  have hv : quadrics v := by
    simp only [v, div_eq_mul_inv]
    exact quadrics_scale (y_quadrics τ) _
  change (quad (net t) r) (pt τ) = (0 : L42) (pt τ)
  rw [at_point (v := v) (fun i => r_apply i τ), quad_net _ hv]
  simp

set_option maxHeartbeats 1200000 in
theorem r_quadrics : quadrics r := by
  have h₁ := r_net ![1,0,0]
  have h₂ := r_net ![0,1,0]
  have h₃ := r_net ![0,0,1]
  simp [quad, net, H₁, H₂, H₃, Fin.sum_univ_succ, Algebra.smul_def, map_ofNat] at h₁ h₂ h₃
  have hn : (2 : L42) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap ℂ L42)).mpr (by norm_num : (2 : ℂ) ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h₁
  · apply mul_left_cancel₀ hn
    linear_combination h₂
  · linear_combination h₃

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L42).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `r₁ − r₂ = 6`; this fixes the scalar in the projective action. -/
theorem r_normalized : r 1 - r 2 = 6 := by
  have hy : y 1 - y 2 = (6 : ℂ) • denom := by
    ext τ
    rw [_root_.sub_apply, smul_apply, y_one_sub_two, smul_eq_mul]
    rfl
  have h := congrArg ratioLinear hy
  rw [map_sub, map_smul] at h
  change r 1 - r 2 = (6 : ℂ) • ratio denom at h
  rw [h, ratio_denom, Algebra.smul_def, mul_one, map_ofNat]

end
end Paper60.OpusBases.X42
