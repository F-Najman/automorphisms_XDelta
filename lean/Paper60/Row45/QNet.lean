import Paper60.Row30.Quad
import Paper60.Row45.JetData
import Paper60.Row45.ZDisc

/-! # The level-45 net in the coordinates (x, y, z, u, v)

`H₁, H₂, H₃` are the symmetric matrices of `x² + 4yz - u²`, `2(xy + 2z² + uv)` and `y² + 4xz - 5v²`
for `quad E x = ∑ᵢⱼ Eᵢⱼ xᵢ xⱼ`. The entries 33, 34, 44 recover the coefficients of a net
element. After subtracting it, a putative relation among the products reduces to a linear
combination of the twelve products `pairs`, which omit `u², uv, v²`. -/

namespace Paper60.Row45
open Row30 (quad)
open Matrix
set_option autoImplicit false

/-- The three quadrics. -/
def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  x 0 ^ 2 + 4 * x 1 * x 2 - x 3 ^ 2 = 0 ∧
  x 0 * x 1 + 2 * x 2 ^ 2 + x 3 * x 4 = 0 ∧
  x 1 ^ 2 + 4 * x 0 * x 2 - 5 * x 4 ^ 2 = 0

noncomputable section

def H₁ : M5 := !![1,0,0,0,0; 0,0,2,0,0; 0,2,0,0,0; 0,0,0,-1,0; 0,0,0,0,0]
def H₂ : M5 := !![0,1,0,0,0; 1,0,0,0,0; 0,0,4,0,0; 0,0,0,0,1; 0,0,0,1,0]
def H₃ : M5 := !![0,0,2,0,0; 0,1,0,0,0; 2,0,0,0,0; 0,0,0,0,0; 0,0,0,0,-5]

/-- The net in the coordinates (x, y, z, u, v). -/
def qnet (t : V3) : M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

end

variable {L : Type*} [Field L] [Algebra ℂ L]

set_option maxHeartbeats 600000 in
/-- Each linear combination of the three symmetric matrices gives a relation. -/
theorem quad_net (x : Fin 5 → L) (hx : quadrics x) (t : V3) : quad (qnet t) x = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hx
  simp [quad, qnet, H₁, H₂, H₃, Fin.sum_univ_succ]
  simp [Algebra.smul_def, map_ofNat]
  linear_combination algebraMap ℂ L (t 0) * h₁ + 2 * algebraMap ℂ L (t 1) * h₂ +
    algebraMap ℂ L (t 2) * h₃

private def coeff (A : M5) (k : Fin 12) : ℂ :=
  let i := (pairs k).1
  let j := (pairs k).2
  if i = j then A i j else A i j + A j i

set_option maxHeartbeats 900000 in
private theorem quad_pairs (A : M5) (hs : Aᵀ = A)
    (h₂ : A 3 3 = 0) (h₃ : A 3 4 = 0) (h₄ : A 4 4 = 0) (x : Fin 5 → L) :
    quad A x = ∑ k, coeff A k • (x (pairs k).1 * x (pairs k).2) := by
  have ht (i j : Fin 5) : A j i = A i j := congrArg (fun M : M5 => M i j) hs
  have h₃' := (ht 3 4).trans h₃
  simp [quad, coeff, pairs, Algebra.smul_def, Fin.sum_univ_succ, h₂, h₃, h₄, h₃']
  ring

private theorem eq_zero_of_coeff (A : M5) (hs : Aᵀ = A)
    (h₂ : A 3 3 = 0) (h₃ : A 3 4 = 0) (h₄ : A 4 4 = 0)
    (hc : ∀ k, coeff A k = 0) : A = 0 := by
  have ht (i j : Fin 5) : A j i = A i j := congrArg (fun M : M5 => M i j) hs
  have hpair (k : Fin 12) : A (pairs k).1 (pairs k).2 = 0 := by
    have h := hc k
    simp only [coeff] at h
    split at h
    · exact h
    · rw [ht (pairs k).1 (pairs k).2, ← two_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have covers : ∀ i j : Fin 5, i ≤ j →
      ((i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4)) ∨ ∃ k, pairs k = (i, j) := by decide
  have hupper (i j : Fin 5) (hij : i ≤ j) : A i j = 0 := by
    rcases covers i j hij with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨k, hk⟩
    · exact h₂
    · exact h₃
    · exact h₄
    · simpa only [hk] using hpair k
  ext i j
  rcases le_total i j with hij | hji
  · exact hupper i j hij
  · exact (ht j i).trans (hupper j i hji)

/-- Read off the coordinates of a member of the net. -/
noncomputable def params (E : M5) : V3 :=
  ![-E 3 3, E 3 4, -E 4 4 / 5]

theorem params_net (t : V3) : params (qnet t) = t := by
  funext i
  fin_cases i <;> simp [params, qnet, H₁, H₂, H₃]

theorem net_symmetric (t : V3) : (qnet t)ᵀ = qnet t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qnet, H₁, H₂, H₃]

/-- With the indicated twelve products independent, every symmetric relation
is the unique net element determined by its three indicated entries. -/
theorem quad_complete (x : Fin 5 → L) (hx : quadrics x)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (E : M5) (hs : Eᵀ = E) (he : quad E x = 0) :
    E = qnet (params E) := by
  let t : V3 := (params E)
  let A := E - qnet t
  have hsA : Aᵀ = A := by rw [show A = E - qnet t from rfl, transpose_sub, hs, net_symmetric]
  have h₂ : A 3 3 = 0 := by simp [A, qnet, t, params, H₁, H₂, H₃]
  have h₃ : A 3 4 = 0 := by simp [A, qnet, t, params, H₁, H₂, H₃]
  have h₄ : A 4 4 = 0 := by simp [A, qnet, t, params, H₁, H₂, H₃]
  have hq : quad A x = 0 := by
    have hsub : quad A x = quad E x - quad (qnet t) x := by
      simp only [A, quad, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hsub, he, quad_net x hx, sub_zero]
  rw [quad_pairs A hsA h₂ h₃ h₄ x] at hq
  exact sub_eq_zero.mp (eq_zero_of_coeff A hsA h₂ h₃ h₄
    (Fintype.linearIndependent_iff.mp hli _ hq))

/-! ### Transport of the net under a projective action -/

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

/-- A projective linear action on the coordinate functions transports the entire net
when its Hessians span all vanishing quadrics. -/
theorem net_transport {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 5 → L) (hq : ∀ t, quad (qnet t) x = 0)
    (hcomplete : ∀ E : M5, E.transpose = E → quad E x = 0 →
      E = qnet (params E))
    (σ : L ≃ₐ[ℂ] L) (A : M5) (ha : A.det ≠ 0) (k : L)
    (hact : ∀ i, (∑ j, A i j • x j) = k * σ (x i)) :
    ∃ B : M3, B.det ≠ 0 ∧ ∀ t : V3, A.transpose * qnet t * A = qnet (B *ᵥ t) := by
  let B : M3 := fun i j => params (A.transpose * ![H₁, H₂, H₃] j * A) i
  have hentry (t : V3)  : params (A.transpose * qnet t * A) = B *ᵥ t := by
    funext i
    fin_cases i <;> simp only [params, Fin.reduceFinMk, qnet, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring
  have htransport (t : V3) : A.transpose * qnet t * A = qnet (B *ᵥ t) := by
    have hsym : (A.transpose * qnet t * A).transpose = A.transpose * qnet t * A := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, net_symmetric, mul_assoc]
    have hzero : quad (A.transpose * qnet t * A) x = 0 := by
      rw [quad_congr]
      simp_rw [hact]
      rw [quad_action, hq, map_zero, mul_zero]
    conv_lhs => rw [hcomplete _ hsym hzero]
    rw [hentry]
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)
  have hcancel (E : M5) : (A⁻¹).transpose * (A.transpose * E * A) * A⁻¹ = E := by
    calc
      _ = (A * A⁻¹).transpose * E * (A * A⁻¹) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hAinv, Matrix.transpose_one, one_mul, mul_one]
  have hinj : Function.Injective B.mulVec := by
    intro t u h
    have heq : A.transpose * qnet t * A = A.transpose * qnet u * A := by
      rw [htransport t, htransport u, h]
    have hnet := congrArg (fun E : M5 => (A⁻¹).transpose * E * A⁻¹) heq
    change (A⁻¹).transpose * (A.transpose * qnet t * A) * A⁻¹ =
      (A⁻¹).transpose * (A.transpose * qnet u * A) * A⁻¹ at hnet
    rw [hcancel, hcancel] at hnet
    exact (params_net t).symm.trans ((congrArg params hnet).trans (params_net u))
  have hB : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨B, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB), htransport⟩

end Paper60.Row45
