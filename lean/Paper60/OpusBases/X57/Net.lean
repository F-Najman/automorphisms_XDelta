import Paper60.Row30.Quad

/-! # The net of quadrics of X₀(57)

In the Atkin–Lehner eigenbasis `y₀, …, y₄` of `X57.Data` (the newforms 57a, 57b, 57c and
`f(τ) ± 3f(3τ)` for the newform `f` of 19a) the canonical curve lies on the three quadrics

* `R₁ = 12x₀² − 40x₁x₂ + 4x₂² + 17x₃² + 7x₄²`,
* `R₂ = x₀x₁ − 4x₀x₂ + 3x₃x₄`,
* `R₃ = 4x₁² − 8x₁x₂ + 4x₂² − 3x₃² + 3x₄²`,

with Hessians `H₁, H₂, H₃` (`xᵀ Hᵢ x = 2Rᵢ`). No quadric has a monomial `xᵢxⱼ` with `i ≤ 2 < j`.

* `quad_complete`: if the twelve monomials other than `x₀², x₀x₁, x₁²` are independent, every
  symmetric `E` with `xᵀ E x = 0` is the member `net (params E)` of the net.
* `net_transport`: a matrix through which an automorphism acts maps the net to itself. -/

namespace Paper60.OpusBases.X57
open Matrix
open Row30 (quad)
set_option autoImplicit false

def H₁ : Row30.M5 :=
  !![24,0,0,0,0; 0,0,-40,0,0; 0,-40,8,0,0; 0,0,0,34,0; 0,0,0,0,14]

def H₂ : Row30.M5 :=
  !![0,1,-4,0,0; 1,0,0,0,0; -4,0,0,0,0; 0,0,0,0,3; 0,0,0,3,0]

def H₃ : Row30.M5 :=
  !![0,0,0,0,0; 0,8,-8,0,0; 0,-8,8,0,0; 0,0,0,-6,0; 0,0,0,0,6]

/-- The member `t₀H₁ + t₁H₂ + t₂H₃` of the net. -/
def net (t : Row30.V3) : Row30.M5 := t 0 • H₁ + t 1 • H₂ + t 2 • H₃

/-- The three quadrics. -/
def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  12 * x 0 ^ 2 - 40 * x 1 * x 2 + 4 * x 2 ^ 2 + 17 * x 3 ^ 2 + 7 * x 4 ^ 2 = 0 ∧
  x 0 * x 1 - 4 * x 0 * x 2 + 3 * x 3 * x 4 = 0 ∧
  4 * x 1 ^ 2 - 8 * x 1 * x 2 + 4 * x 2 ^ 2 - 3 * x 3 ^ 2 + 3 * x 4 ^ 2 = 0

/-- The twelve quadratic monomials other than `x₀², x₀x₁, x₁²`. -/
def pairs12 : Fin 12 → Fin 5 × Fin 5 :=
  ![(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]

theorem net_apply (t : Row30.V3) (i j : Fin 5) :
    net t i j = t 0 * H₁ i j + t 1 * H₂ i j + t 2 * H₃ i j := by
  simp [net]

section Complete

variable {L : Type*} [Field L] [Algebra ℂ L]

set_option maxHeartbeats 1000000 in
/-- Each member of the net gives a relation. -/
theorem quad_net (x : Fin 5 → L) (hx : quadrics x) (t : Row30.V3) : quad (net t) x = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hx
  simp only [quad, net_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Algebra.smul_def, map_add,
    map_mul]
  simp [H₁, H₂, H₃, map_ofNat]
  linear_combination 2 * algebraMap ℂ L (t 0) * h₁ + 2 * algebraMap ℂ L (t 1) * h₂ +
    2 * algebraMap ℂ L (t 2) * h₃

private def coeff (A : Row30.M5) (k : Fin 12) : ℂ :=
  let i := (pairs12 k).1
  let j := (pairs12 k).2
  if i = j then A i j else A i j + A j i

set_option maxHeartbeats 1000000 in
private theorem quad_pairs (A : Row30.M5) (hs : Aᵀ = A)
    (h₀ : A 0 0 = 0) (h₁ : A 0 1 = 0) (h₂ : A 1 1 = 0) (x : Fin 5 → L) :
    quad A x = ∑ k, coeff A k • (x (pairs12 k).1 * x (pairs12 k).2) := by
  have ht (i j : Fin 5) : A j i = A i j := congrArg (fun M : Row30.M5 => M i j) hs
  have h₁' := (ht 0 1).trans h₁
  simp [quad, coeff, pairs12, Algebra.smul_def, Fin.sum_univ_succ, h₀, h₁, h₂, h₁']
  ring

private theorem eq_zero_of_coeff (A : Row30.M5) (hs : Aᵀ = A)
    (h₀ : A 0 0 = 0) (h₁ : A 0 1 = 0) (h₂ : A 1 1 = 0)
    (hc : ∀ k, coeff A k = 0) : A = 0 := by
  have ht (i j : Fin 5) : A j i = A i j := congrArg (fun M : Row30.M5 => M i j) hs
  have hpair (k : Fin 12) : A (pairs12 k).1 (pairs12 k).2 = 0 := by
    have h := hc k
    simp only [coeff] at h
    split at h
    · exact h
    · rw [ht (pairs12 k).1 (pairs12 k).2, ← two_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have covers : ∀ i j : Fin 5, i ≤ j →
      ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1)) ∨ ∃ k, pairs12 k = (i, j) := by
    decide
  have hupper (i j : Fin 5) (hij : i ≤ j) : A i j = 0 := by
    rcases covers i j hij with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨k, hk⟩
    · exact h₀
    · exact h₁
    · exact h₂
    · simpa only [hk] using hpair k
  ext i j
  rcases le_total i j with hij | hji
  · exact hupper i j hij
  · exact (ht j i).trans (hupper j i hji)

/-- Read off the coordinates of a member of the net from the entries 00, 01, 11. -/
noncomputable def params (E : Row30.M5) : Row30.V3 :=
  ![E 0 0 / 24, E 0 1, E 1 1 / 8]

theorem params_net (t : Row30.V3) : params (net t) = t := by
  funext i
  fin_cases i <;> simp [params, net, H₁, H₂, H₃]

theorem net_symmetric (t : Row30.V3) : (net t)ᵀ = net t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [net, H₁, H₂, H₃]

/-- With the twelve products independent, every symmetric relation is the member of the net
determined by its entries 00, 01, 11. -/
theorem quad_complete (x : Fin 5 → L) (hx : quadrics x)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs12 a).1 * x (pairs12 a).2))
    (E : Row30.M5) (hs : Eᵀ = E) (he : quad E x = 0) :
    E = net (params E) := by
  let t : Row30.V3 := params E
  let A := E - net t
  have hsA : Aᵀ = A := by rw [show A = E - net t from rfl, transpose_sub, hs, net_symmetric]
  have h₀ : A 0 0 = 0 := by simp [A, net, t, params, H₁, H₂, H₃]
  have h₁ : A 0 1 = 0 := by simp [A, net, t, params, H₁, H₂, H₃]
  have h₂ : A 1 1 = 0 := by simp [A, net, t, params, H₁, H₂, H₃]
  have hq : quad A x = 0 := by
    have hsub : quad A x = quad E x - quad (net t) x := by
      simp only [A, quad, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hsub, he, quad_net x hx, sub_zero]
  rw [quad_pairs A hsA h₀ h₁ h₂ x] at hq
  exact sub_eq_zero.mp (eq_zero_of_coeff A hsA h₀ h₁ h₂
    (Fintype.linearIndependent_iff.mp hli _ hq))

end Complete

section Transport

private theorem quad_eq_dot {L : Type*} [Field L] [Algebra ℂ L]
    (E : Row30.M5) (x : Fin 5 → L) :
    quad E x = x ⬝ᵥ ((E.map (algebraMap ℂ L)) *ᵥ x) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, Algebra.smul_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem quad_congr {L : Type*} [Field L] [Algebra ℂ L]
    (A E : Row30.M5) (x : Fin 5 → L) :
    quad (A.transpose * E * A) x = quad E (fun i => ∑ j, A i j • x j) := by
  have hvec : (fun i => ∑ j, A i j • x j) = (A.map (algebraMap ℂ L)) *ᵥ x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
  rw [hvec, quad_eq_dot, quad_eq_dot]
  simp only [Matrix.map_mul, Matrix.transpose_map, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem quad_action {L : Type*} [Field L] [Algebra ℂ L]
    (E : Row30.M5) (x : Fin 5 → L) (σ : L ≃ₐ[ℂ] L) (k : L) :
    quad E (fun i => k * σ (x i)) = k ^ 2 * σ (quad E x) := by
  simp only [quad, Algebra.smul_def, map_sum, map_mul, AlgEquiv.commutes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A projective linear action on the coordinates transports the net. -/
theorem net_transport {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 5 → L) (hq : ∀ t, quad (net t) x = 0)
    (hcomplete : ∀ E : Row30.M5, E.transpose = E → quad E x = 0 → E = net (params E))
    (σ : L ≃ₐ[ℂ] L) (A : Row30.M5) (ha : A.det ≠ 0) (k : L)
    (hact : ∀ i, (∑ j, A i j • x j) = k * σ (x i)) :
    ∃ B : Row30.M3, B.det ≠ 0 ∧ ∀ t : Row30.V3, A.transpose * net t * A = net (B *ᵥ t) := by
  let B : Row30.M3 := fun i j => params (A.transpose * ![H₁, H₂, H₃] j * A) i
  have hentry (t : Row30.V3) : params (A.transpose * net t * A) = B *ᵥ t := by
    funext i
    fin_cases i <;> simp only [params, Fin.reduceFinMk, net, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  have htransport (t : Row30.V3) : A.transpose * net t * A = net (B *ᵥ t) := by
    have hsym : (A.transpose * net t * A).transpose = A.transpose * net t * A := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, net_symmetric, mul_assoc]
    have hzero : quad (A.transpose * net t * A) x = 0 := by
      rw [quad_congr]
      simp_rw [hact]
      rw [quad_action, hq, map_zero, mul_zero]
    conv_lhs => rw [hcomplete _ hsym hzero]
    rw [hentry]
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)
  have hcancel (E : Row30.M5) : (A⁻¹).transpose * (A.transpose * E * A) * A⁻¹ = E := by
    calc
      _ = (A * A⁻¹).transpose * E * (A * A⁻¹) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [hAinv, Matrix.transpose_one, one_mul, mul_one]
  have hinj : Function.Injective B.mulVec := by
    intro t u h
    have heq : A.transpose * net t * A = A.transpose * net u * A := by
      rw [htransport t, htransport u, h]
    have hnet := congrArg (fun E : Row30.M5 => (A⁻¹).transpose * E * A⁻¹) heq
    change (A⁻¹).transpose * (A.transpose * net t * A) * A⁻¹ =
      (A⁻¹).transpose * (A.transpose * net u * A) * A⁻¹ at hnet
    rw [hcancel, hcancel] at hnet
    exact (params_net t).symm.trans ((congrArg params hnet).trans (params_net u))
  have hB : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨B, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB), htransport⟩

end Transport

end Paper60.OpusBases.X57
