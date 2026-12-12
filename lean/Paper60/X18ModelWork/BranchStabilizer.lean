import Paper60.IndependentWork.DiagonalSextic

/-! The branch stabilizer of the explicit level-18 sextic in `logs/models/t_small.log`. -/

namespace Paper60.X18ModelWork.BranchStabilizer

open Polynomial OnePoint
open Paper60.IndependentWork.X13BranchStabilizer
open Paper60.IndependentWork.DiagonalSextic (stabilizerMaps ncard_stabilizerMaps_smul
  ncard_stabilizerMaps_diagonal)
open scoped MatrixGroups Pointwise

variable {K : Type*}

/-- The sextic in the level-18 row of the Magma computation. -/
def f18 [CommRing K] (x : K) : K :=
  x ^ 6 - 2 * x ^ 5 + 5 * x ^ 4 - 10 * x ^ 3 + 10 * x ^ 2 - 4 * x + 1

noncomputable def f18Poly (K : Type*) [CommRing K] : K[X] := f18 X

theorem f18Poly_natDegree [Field K] : (f18Poly K).natDegree = 6 := by
  unfold f18Poly f18
  compute_degree!

theorem eval_f18Poly [CommRing K] (x : K) : (f18Poly K).eval x = f18 x := by
  simp [f18Poly, f18]

/-- The Euclidean algorithm certificate for the model polynomial and its derivative. -/
theorem f18Poly_separable [Field K] [CharZero K] : (f18Poly K).Separable := by
  have hd : (f18Poly K).derivative = 6 * X ^ 5 - 10 * X ^ 4 + 20 * X ^ 3 -
      30 * X ^ 2 + 20 * X - 4 := by
    simp only [f18Poly, f18, derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
      derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
    ring
  let a : K[X] := 428 - 420 * X + 270 * X ^ 2 - 160 * X ^ 3 + 60 * X ^ 4
  let b : K[X] := 71 - 178 * X + 135 * X ^ 2 - 65 * X ^ 3 + 30 * X ^ 4 - 10 * X ^ 5
  have h : a * f18Poly K + b * (f18Poly K).derivative = 144 := by
    rw [hd]
    unfold a b f18Poly f18
    ring
  refine ⟨C (144 : K)⁻¹ * a, C (144 : K)⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_ofNat C 144, ← C_mul]
  norm_num

/-- The homogeneous sextic in the original coordinates. -/
def F18 [CommRing K] (x z : K) : K :=
  x ^ 6 - 2 * x ^ 5 * z + 5 * x ^ 4 * z ^ 2 - 10 * x ^ 3 * z ^ 3 +
    10 * x ^ 2 * z ^ 4 - 4 * x * z ^ 5 + z ^ 6

section Field

variable [Field K] [CharZero K]

omit [CharZero K] in
theorem F18_div (x z : K) (hz : z ≠ 0) : F18 x z = z ^ 6 * f18 (x / z) := by
  unfold F18 f18
  field_simp

omit [CharZero K] in
/-- The same projective change of coordinates as for `X₁(13)` diagonalizes this sextic. -/
theorem F18_diagonal {s : K} (hs : s ^ 2 = -3) (u v : K) :
    F18 ((1 - s) * u - (1 + s) * v) (2 * u - 2 * v) =
      96 * Fd (1 - s) (-20) (1 + s) u v := by
  have h3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  have h4 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; norm_num
  have h5 : s ^ 5 = 9 * s := by rw [pow_succ, h4]
  have h6 : s ^ 6 = -27 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]; norm_num
  simp only [F18, Fd]
  ring_nf
  rw [hs, h3, h4, h5, h6]
  ring

omit [CharZero K] in
private theorem coefficients_mul {s : K} (hs : s ^ 2 = -3) : (1 - s) * (1 + s) = 4 := by
  linear_combination -hs

def branchPoints (K : Type*) [Field K] : Set (OnePoint K) :=
  zeroSet (fun x : K ↦ f18 x = 0)

variable [DecidableEq K]

private theorem P0_mem_branchPoints_iff {s : K} (hs : s ^ 2 = -3) (p : OnePoint K) :
    p ∈ branchPointsDiag (1 - s) (-20) (1 + s) ↔ P0 s hs • p ∈ branchPoints K := by
  induction p using OnePoint.rec with
  | infty =>
    simp only [branchPointsDiag, infty_not_mem_zeroSet, false_iff, smul_infty_eq_ite, P0,
      mk2_10, mk2_00, two_ne_zero, ite_false, branchPoints, coe_mem_zeroSet]
    intro h
    have h' := F18_diagonal hs 1 0
    norm_num [Fd] at h'
    rw [F18_div _ _ two_ne_zero, h, mul_zero] at h'
    have hα : (1 - s) = 0 := (mul_eq_zero.mp h'.symm).resolve_left (by norm_num)
    have hprod := coefficients_mul hs
    rw [hα, zero_mul] at hprod
    norm_num at hprod
  | coe u =>
    rw [smul_some_eq_ite]
    simp only [P0, mk2_00, mk2_01, mk2_10, mk2_11, branchPointsDiag, coe_mem_zeroSet,
      ← sub_eq_add_neg]
    by_cases hz : 2 * u - 2 = 0
    · rw [ite_eq_left hz]
      have hu : u = 1 := by linear_combination hz / 2
      subst u
      simp only [branchPoints, infty_not_mem_zeroSet, iff_false]
      intro h
      simp only [Fd, one_pow, mul_one] at h
      have he : (-18 : K) = 0 := by linear_combination h
      norm_num at he
    · rw [ite_eq_right hz, branchPoints, coe_mem_zeroSet]
      have h := F18_diagonal hs u 1
      simp only [mul_one] at h
      rw [F18_div _ _ hz] at h
      constructor
      · intro h0
        rw [h0, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
      · intro h0
        rw [h0, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- The branch set of the published level-18 model has a projective stabilizer of order six. -/
theorem ncard_branch_stabilizer [IsAlgClosed K] :
    (stabilizerMaps (branchPoints K)).ncard = 6 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) (by decide : 0 < 2)
  have hb : branchPoints K = P0 s hs • branchPointsDiag (1 - s) (-20) (1 + s) := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem, P0_mem_branchPoints_iff hs, smul_inv_smul]
  have hprod := coefficients_mul hs
  have hn : (1 - s) * (1 + s) ≠ 0 := by rw [hprod]; norm_num
  rw [hb, ncard_stabilizerMaps_smul]
  apply ncard_stabilizerMaps_diagonal (left_ne_zero_of_mul hn) (by norm_num)
    (right_ne_zero_of_mul hn)
  · rw [show 4 * (1 - s) * (1 + s) = 4 * ((1 - s) * (1 + s)) by ring, hprod]
    norm_num
  · rw [show 50 * (1 - s) * (1 + s) = 50 * ((1 - s) * (1 + s)) by ring, hprod]
    norm_num

end Field

end Paper60.X18ModelWork.BranchStabilizer
