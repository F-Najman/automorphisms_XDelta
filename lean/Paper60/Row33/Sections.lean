import Paper60.Row33.Rank
import Paper60.Row33.PolesRatios
import Paper60.Row33.Complete
import Paper60.Row33.FormsJet
import Paper60.Row33.Forms
import Paper60.Row33.Sturm

/-! # The complete canonical coordinates on the compact curve of row 11 -/
namespace Paper60.Row33
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open Row30 (quad)
open scoped UpperHalfPlane
noncomputable section

abbrev L33 := MeromorphicFunction Y

theorem etaForm_jets : HasJets etaForm := by
  intro i n
  rw [width_one]
  exact qExpansion_etaForm i n

theorem etaForm_quadrics (τ : ℍ) : quadrics (fun i => etaForm i τ) :=
  eval_relations etaForm_jets τ

def r (i : Fin 5) : L33 := ratio (etaCuspForm etaForm_quadrics i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 5) (τ : ℍ) :
    r i (pt τ) = ((etaForm i τ / denom τ ^ 3 : ℂ) : OnePoint ℂ) := by
  rw [r, pt, ratio_apply_ofQuotient, etaCuspForm_apply, div_div, ← pow_succ]

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G33 k) (hm : LinearIndependent ℂ m)
    (x : ι → L33) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm G33 k →ₗ[ℂ] ℂ :=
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
  lift_independence _ (sections_independent etaForm_jets)
    r (fun τ => denom τ ^ 3) (fun τ => pow_ne_zero 3 (denom_ne_zero τ)) r_apply

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 12 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ (products_independent etaForm_jets)
    _ (fun τ => denom τ ^ 3 * denom τ ^ 3)
    (fun τ => mul_ne_zero ((pow_ne_zero 3 (denom_ne_zero τ))) ((pow_ne_zero 3 (denom_ne_zero τ))))
  intro a τ
  have he := mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)
  rw [div_mul_div_comm] at he
  exact he

theorem r_normalized : r 1 = 1 := by
  rw [r, etaCuspForm_one]
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L33).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

private theorem at_point {x : Fin 5 → L33} {v : Fin 5 → ℂ} {p : Y}
    (hv : ∀ i, x i p = (v i : OnePoint ℂ)) (E : M5) :
    (quad E x) p = ((quad E v : ℂ) : OnePoint ℂ) := by
  unfold quad
  refine sum_apply_of_eq_coe fun i _ => sum_apply_of_eq_coe fun j _ => ?_
  rw [Algebra.smul_def]
  exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (E i j)) _)
    (mul_apply_of_eq_coe (hv i) (hv j))

theorem r_net (t : V3) : quad (net t) r = 0 := by
  apply MeromorphicFunction.ext
  apply congrFun ((quad (net t) r).continuous.ext_on dense_range_ofQuotient (0 : L33).continuous _)
  rintro _ ⟨p,rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  let v (i : Fin 5) := etaForm i τ / denom τ ^ 3
  have hv : quadrics v := by
    simp only [v, div_eq_mul_inv]
    exact quadrics_scale (etaForm_quadrics τ) _
  change (quad (net t) r) (pt τ) = (0 : L33) (pt τ)
  rw [at_point (v := v) (fun i => r_apply i τ), quad_net _ hv]
  simp

set_option maxHeartbeats 1200000 in
theorem r_quadrics : quadrics r := by
  have h₁ := r_net ![1,0,0]
  have h₂ := r_net ![0,1,0]
  have h₃ := r_net ![0,0,1]
  simp [quad, net, H₁, H₂, H₃, Fin.sum_univ_succ, Algebra.smul_def, map_ofNat] at h₁ h₂ h₃
  have hn : (6 : L33) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap ℂ L33)).mpr (by norm_num : (6 : ℂ) ≠ 0)
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁
  · apply mul_left_cancel₀ hn
    linear_combination h₂-h₁+4*h₃
  · apply mul_left_cancel₀ hn
    linear_combination h₂-h₁-2*h₃

end
end Paper60.Row33
