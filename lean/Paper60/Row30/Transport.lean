import Paper60.Row30.Quad

/-! # Transport of the level-30 net under a projective action -/

namespace Paper60.Row30
open Matrix
set_option autoImplicit false

private theorem quad_eq_dot {L : Type*} [Field L] [Algebra ℂ L]
    (E : M5) (x : Fin 5 → L) :
    quad E x = x ⬝ᵥ ((E.map (algebraMap ℂ L)) *ᵥ x) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, Algebra.smul_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem quad_congr {L : Type*} [Field L] [Algebra ℂ L]
    (A E : M5) (x : Fin 5 → L) :
    quad (A.transpose * E * A) x = quad E (fun i => ∑ j, A i j • x j) := by
  have hvec : (fun i => ∑ j, A i j • x j) = (A.map (algebraMap ℂ L)) *ᵥ x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
  rw [hvec, quad_eq_dot, quad_eq_dot]
  simp only [Matrix.map_mul, Matrix.transpose_map, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem quad_action {L : Type*} [Field L] [Algebra ℂ L]
    (E : M5) (x : Fin 5 → L) (σ : L ≃ₐ[ℂ] L) (k : L) :
    quad E (fun i => k * σ (x i)) = k ^ 2 * σ (quad E x) := by
  simp only [quad, Algebra.smul_def, map_sum, map_mul, AlgEquiv.commutes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem net_entry (t : V3) (i : Fin 3) : net t 0 i.succ.succ = t i := by
  fin_cases i <;> norm_num [net, H₁, H₂, H₃, Matrix.add_apply, Matrix.smul_apply]

/-- A projective linear action on the coordinate functions transports the entire net
when its Hessians span all vanishing quadrics. -/
theorem net_transport {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 5 → L) (hq : ∀ t, quad (net t) x = 0)
    (hcomplete : ∀ E : M5, E.transpose = E → quad E x = 0 →
      E = net ![E 0 2, E 0 3, E 0 4])
    (σ : L ≃ₐ[ℂ] L) (A : M5) (ha : A.det ≠ 0) (k : L)
    (hact : ∀ i, (∑ j, A i j • x j) = k * σ (x i)) :
    ∃ B : M3, B.det ≠ 0 ∧ ∀ t : V3, A.transpose * net t * A = net (B *ᵥ t) := by
  let B : M3 := fun i j => (A.transpose * ![H₁, H₂, H₃] j * A) 0 i.succ.succ
  have hentry (t : V3) (i : Fin 3) : (A.transpose * net t * A) 0 i.succ.succ = (B *ᵥ t) i := by
    simp only [net, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have htransport (t : V3) : A.transpose * net t * A = net (B *ᵥ t) := by
    have hsym : (A.transpose * net t * A).transpose = A.transpose * net t * A := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, net_symmetric, mul_assoc]
    have hzero : quad (A.transpose * net t * A) x = 0 := by
      rw [quad_congr]
      simp_rw [hact]
      rw [quad_action, hq, map_zero, mul_zero]
    conv_lhs => rw [hcomplete _ hsym hzero]
    congr 1
    funext i
    fin_cases i
    · exact hentry t 0
    · exact hentry t 1
    · exact hentry t 2
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)
  have hcancel (E : M5) : (A⁻¹).transpose * (A.transpose * E * A) * A⁻¹ = E := by
    calc
      _ = (A * A⁻¹).transpose * E * (A * A⁻¹) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hAinv, Matrix.transpose_one, one_mul, mul_one]
  have hinj : Function.Injective B.mulVec := by
    intro t u h
    have heq : A.transpose * net t * A = A.transpose * net u * A := by
      rw [htransport t, htransport u, h]
    have hnet := congrArg (fun E : M5 => (A⁻¹).transpose * E * A⁻¹) heq
    change (A⁻¹).transpose * (A.transpose * net t * A) * A⁻¹ =
      (A⁻¹).transpose * (A.transpose * net u * A) * A⁻¹ at hnet
    rw [hcancel, hcancel] at hnet
    funext i
    rw [← net_entry t i, ← net_entry u i, hnet]
  have hB : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨B, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB), htransport⟩

end Paper60.Row30
