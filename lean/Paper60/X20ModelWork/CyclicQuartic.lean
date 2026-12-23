import Paper60.X20ModelWork.PlaneQuartic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A cyclic quartic presentation of the level-20 model and its Hessian. -/

namespace Paper60.X20ModelWork.CyclicQuartic

open PlaneQuartic
open Polynomial
open scoped Matrix IntermediateField

/-- The binary quartic appearing after rewriting in the coordinate `a - 2c`. -/
def binaryQuartic {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 4 - 8 * a ^ 2 * b ^ 2 + 8 * a * b ^ 3

theorem cyclic_equation {R : Type*} [CommRing R] (a b c : R) :
    8 * quartic a b c = binaryQuartic a b - (a - 2 * c) ^ 4 := by
  unfold quartic binaryQuartic
  ring

theorem binaryQuartic_factor {R : Type*} [CommRing R] (a b : R) :
    binaryQuartic a b = a * (a - 2 * b) * (a ^ 2 + 2 * a * b - 4 * b ^ 2) := by
  unfold binaryQuartic
  ring

/-- The cyclic quartic coordinates generate the meromorphic function field of X₁(20). -/
theorem exists_cyclic_quartic_generators :
    ∃ u z : QuarticIdentity.F20curve, z ^ 4 = binaryQuartic u 1 ∧ ℂ⟮u, z⟯ = ⊤ := by
  obtain ⟨a, b, hq, hb, hgen⟩ := exists_plane_quartic_generators
  let F := QuarticIdentity.F20curve
  let u := a / b
  let z := (a - 2) / b
  let E := ℂ⟮u, z⟯
  have he : (a - 2) ^ 4 = binaryQuartic a b := by
    have h := cyclic_equation a b (1 : F)
    rw [hq, mul_zero, mul_one] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hz : z ^ 4 = binaryQuartic u 1 := by
    unfold z u
    unfold binaryQuartic at he ⊢
    field_simp [hb]
    linear_combination he
  refine ⟨u, z, hz, ?_⟩
  have hu : u ∈ E := IntermediateField.mem_adjoin_pair_left ℂ u z
  have hze : z ∈ E := IntermediateField.mem_adjoin_pair_right ℂ u z
  have hdiff : (u - z) * b = 2 := by
    unfold u z
    rw [sub_mul, div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hb]
    ring
  have hdiff₀ : u - z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdiff
    have h2 : (2 : F) ≠ 0 := by
      simpa only [map_ofNat] using
        (_root_.map_ne_zero (algebraMap ℂ F)).mpr (by norm_num : (2 : ℂ) ≠ 0)
    exact h2 hdiff.symm
  have hb' : b ∈ E := by
    rw [show b = 2 / (u - z) from (eq_div_iff hdiff₀).mpr (by rw [mul_comm, hdiff])]
    exact div_mem (E.natCast_mem 2) (sub_mem hu hze)
  have ha' : a ∈ E := by
    rw [show a = u * b from (div_mul_cancel₀ _ hb).symm]
    exact mul_mem hu hb'
  have hle : ℂ⟮a, b⟯ ≤ E := IntermediateField.adjoin_le_iff.mpr (by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ha'
    · exact hb')
  rw [hgen] at hle
  exact top_unique hle

/-- The degree-four factor of the Hessian in the cyclic coordinates. -/
def binaryHessian {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 4 - 3 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 4 * a * b ^ 3 + 3 * b ^ 4

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The zeros of the homogeneous binary quartic in the cyclic presentation. -/
theorem binaryQuartic_zero_iff {s : K} (hs : s ^ 2 = 5) (a b : K) :
    binaryQuartic a b = 0 ↔
      a = 0 ∨ a = 2 * b ∨ a = (-1 + s) * b ∨ a = (-1 - s) * b := by
  have h : a ^ 2 + 2 * a * b - 4 * b ^ 2 =
      (a - (-1 + s) * b) * (a - (-1 - s) * b) := by
    linear_combination b ^ 2 * hs
  rw [binaryQuartic_factor, h]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

noncomputable def cyclicPolynomial : MvPolynomial (Fin 3) K :=
  binaryQuartic (MvPolynomial.X 0) (MvPolynomial.X 1) - MvPolynomial.X 2 ^ 4

omit [CharZero K] in
@[local simp] private theorem pderiv_nat (i : Fin 3) (n : ℕ) :
    MvPolynomial.pderiv i (n : MvPolynomial (Fin 3) K) = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 3) K)]
  exact MvPolynomial.pderiv_C

omit [CharZero K] in
@[local simp] private theorem pderiv_ofNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (ofNat(n) : MvPolynomial (Fin 3) K) = 0 :=
  pderiv_nat i n

omit [CharZero K] in
private theorem gradientA (a b z : K) :
    (MvPolynomial.pderiv 0 (cyclicPolynomial (K := K))).eval ![a, b, z] =
      4 * a ^ 3 - 16 * a * b ^ 2 + 8 * b ^ 3 := by
  simp [cyclicPolynomial, binaryQuartic, MvPolynomial.pderiv_X]
  ring

omit [CharZero K] in
private theorem gradientB (a b z : K) :
    (MvPolynomial.pderiv 1 (cyclicPolynomial (K := K))).eval ![a, b, z] =
      -16 * a ^ 2 * b + 24 * a * b ^ 2 := by
  simp [cyclicPolynomial, binaryQuartic, MvPolynomial.pderiv_X]
  ring

omit [CharZero K] in
private theorem gradientZ (a b z : K) :
    (MvPolynomial.pderiv 2 (cyclicPolynomial (K := K))).eval ![a, b, z] = -4 * z ^ 3 := by
  simp [cyclicPolynomial, binaryQuartic, MvPolynomial.pderiv_X]

/-- The partials in the cyclic coordinates have only the zero common solution. -/
theorem gradient_eq_zero {a b z : K}
    (h : ∀ i, (MvPolynomial.pderiv i (cyclicPolynomial (K := K))).eval ![a, b, z] = 0) :
    a = 0 ∧ b = 0 ∧ z = 0 := by
  have ha := (gradientA a b z).symm.trans (h 0)
  have hb := (gradientB a b z).symm.trans (h 1)
  have hz := (gradientZ a b z).symm.trans (h 2)
  have hz₀ : z = 0 := by
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hb₀ : a * b * (3 * b - 2 * a) = 0 := by linear_combination hb / 8
  by_cases ha₀ : a = 0
  · rw [ha₀] at ha
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, zero_sub, neg_zero, zero_add] at ha
    exact ⟨ha₀, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ha).resolve_left (by norm_num)), hz₀⟩
  rcases mul_eq_zero.mp hb₀ with hab | hrel
  · have hzero := (mul_eq_zero.mp hab).resolve_left ha₀
    rw [hzero] at ha
    simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, add_zero] at ha
    exact (ha₀ (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ha).resolve_left (by norm_num)))).elim
  · have hba : b = 2 * a / 3 := by linear_combination hrel / 3
    rw [hba] at ha
    have hc : (-20 / 27 : K) * a ^ 3 = 0 := by linear_combination ha
    exact (ha₀ (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc).resolve_left (by norm_num)))).elim

omit [CharZero K] in
/-- The determinant of the Hessian of the cyclic presentation factors as a square of its
third coordinate and a squarefree binary form. -/
theorem hessian_factor (a b z : K) :
    Matrix.det (Matrix.of fun i j : Fin 3 ↦ (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (cyclicPolynomial (K := K)))).eval ![a, b, z]) =
      2304 * z ^ 2 * binaryHessian a b := by
  rw [Matrix.det_fin_three]
  unfold cyclicPolynomial binaryQuartic binaryHessian
  simp [MvPolynomial.pderiv_X]
  ring

theorem binaryHessian_separable : (binaryHessian (X : K[X]) 1).Separable := by
  let f := binaryHessian (X : K[X]) 1
  have hd : f.derivative = 4 * X ^ 3 - 9 * X ^ 2 + 8 * X - 4 := by
    simp [f, binaryHessian, derivative_pow, derivative_mul, derivative_X,
      derivative_ofNat, map_ofNat]
    ring
  let A : K[X] := 16 * X ^ 2 + 8 * X + 29
  let B : K[X] := -4 * X ^ 3 + X ^ 2 - 7 * X + 8
  have h : A * f + B * f.derivative = 55 := by
    rw [hd]
    unfold A B f binaryHessian
    ring
  refine ⟨C (55 : K)⁻¹ * A, C (55 : K)⁻¹ * B, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_ofNat C 55, ← C_mul]
  norm_num

end Paper60.X20ModelWork.CyclicQuartic
