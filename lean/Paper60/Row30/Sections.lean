import Paper60.Row30.Rank
import Paper60.Row30.PolesRatios

/-! # The canonical functions and their products in the field of the actual curve -/

namespace Paper60.Row30
open SectionEight.Thirty (Y)
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

abbrev L30 := MeromorphicFunction Y

def coord (i : Fin 5) : CuspForm G30 2 :=
  ∑ j, (changeMatrix i j : ℂ) • etaCuspForm j

def r (i : Fin 5) : L30 := ratio (coord i)

theorem coord_apply (i : Fin 5) (τ : ℍ) :
    coord i τ = echelon etaForm i τ := by
  let ev : CuspForm G30 2 →ₗ[ℂ] ℂ :=
    { toFun m := m τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev (coord i) = _
  rw [coord, map_sum, echelon_eval]
  simp only [map_smul, smul_eq_mul]
  rfl

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 5) (τ : ℍ) :
    r i (pt τ) = ((echelon etaForm i τ / etaCuspForm 0 τ : ℂ) : OnePoint ℂ) := by
  rw [r, pt, ratio_apply_ofQuotient, coord_apply]

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G30 k) (hm : LinearIndependent ℂ m)
    (x : ι → L30) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm G30 k →ₗ[ℂ] ℂ :=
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
  lift_independence _ (sections_independent (echelon_coeff _ qExpansion_etaForm))
    r _ etaCuspForm_ne_zero r_apply

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 12 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ (products_independent (echelon_coeff _ qExpansion_etaForm))
    _ (fun τ => etaCuspForm 0 τ * etaCuspForm 0 τ)
    (fun τ => mul_ne_zero (etaCuspForm_ne_zero τ) (etaCuspForm_ne_zero τ))
  intro a τ
  have he := mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)
  rw [div_mul_div_comm] at he
  exact he

theorem r_normalized : r 0 - 3 * r 1 + r 2 + 3 * r 3 - r 4 = 12 := by
  have h : coord 0 - (3 : ℂ) • coord 1 + coord 2 + (3 : ℂ) • coord 3 - coord 4 =
      (12 : ℂ) • etaCuspForm 0 := by
    simp [coord, changeMatrix, Fin.sum_univ_succ]
    module
  have hratio : ratioLinear (etaCuspForm 0) = 1 := by
    apply MeromorphicFunction.ext
    apply congrFun ((ratio (etaCuspForm 0)).continuous.ext_on dense_range_ofQuotient
      (1 : L30).continuous _)
    rintro _ ⟨p, rfl⟩
    refine Quotient.inductionOn p (fun τ => ?_)
    simp [ratio_apply_ofQuotient, etaCuspForm_ne_zero]
  have he := congrArg ratioLinear h
  simp only [map_add, map_sub, map_smul, hratio, Algebra.smul_def, map_ofNat, mul_one] at he
  exact he

private theorem rel_eval (p : Y) (x : Fin 5 → L30) (v : Fin 5 → ℂ)
    (h : ∀ i, x i p = (v i : OnePoint ℂ)) (q : Fin 3) :
    (rel (fun i j => x i * x j) q) p =
      ((rel (fun i j => v i * v j) q : ℂ) : OnePoint ℂ) := by
  let m (i j : Fin 5) := mul_apply_of_eq_coe (h i) (h j)
  fin_cases q <;> simp only [rel, Matrix.cons_val, Fin.reduceFinMk]
  · exact sub_apply_of_eq_coe (add_apply_of_eq_coe
      (sub_apply_of_eq_coe (add_apply_of_eq_coe
        (add_apply_of_eq_coe (sub_apply_of_eq_coe (m 0 2) (m 1 1)) (m 1 4)) (m 2 3))
          (m 2 4)) (m 3 3)) (add_apply_of_eq_coe (m 3 4) (m 3 4))
  · exact sub_apply_of_eq_coe (sub_apply_of_eq_coe (add_apply_of_eq_coe
      (sub_apply_of_eq_coe (m 0 3) (m 1 2)) (m 2 4)) (m 3 3)) (m 4 4)
  · exact sub_apply_of_eq_coe (sub_apply_of_eq_coe (add_apply_of_eq_coe
      (add_apply_of_eq_coe (sub_apply_of_eq_coe (m 0 4) (m 1 3)) (m 2 3)) (m 3 3))
        (add_apply_of_eq_coe (m 3 4) (m 3 4))) (m 4 4)

private theorem rel_r (q : Fin 3) : rel (fun i j => r i * r j) q = 0 := by
  apply MeromorphicFunction.ext
  apply congrFun ((rel (fun i j => r i * r j) q).continuous.ext_on dense_range_ofQuotient
    (0 : L30).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  let v (i : Fin 5) := echelon etaForm i τ / etaCuspForm 0 τ
  change (rel (fun i j => r i * r j) q) (pt τ) = (0 : L30) (pt τ)
  trans ((rel (fun i j => v i * v j) q : ℂ) : OnePoint ℂ)
  · exact rel_eval (pt τ) r v (fun i => r_apply i τ) q
  · have hq : quadrics v := by
      have hh := etaForm_quadrics τ
      unfold quadrics at hh ⊢
      simp only [v, echelon_eval]
      have hd := etaCuspForm_ne_zero τ
      obtain ⟨h₁,h₂,h₃⟩ := hh
      refine ⟨?_,?_,?_⟩ <;> field_simp <;>
        first | linear_combination h₁ | linear_combination h₂ | linear_combination h₃
    have hz : rel (fun i j => v i * v j) q = 0 := by
      obtain ⟨h₁,h₂,h₃⟩ := hq
      fin_cases q <;> simp only [rel, Matrix.cons_val, Fin.reduceFinMk]
      · linear_combination h₁
      · linear_combination h₂
      · linear_combination h₃
    simp [hz]

theorem r_quadrics : quadrics r := by
  have h₁ := rel_r 0
  have h₂ := rel_r 1
  have h₃ := rel_r 2
  simp only [rel, Matrix.cons_val] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁, by linear_combination h₂, by linear_combination h₃⟩

end
end Paper60.Row30
