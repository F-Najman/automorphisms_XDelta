import Mathlib.LinearAlgebra.Semisimple

/-! # Commutation with the diamond from commutation with Frobenius squared

Let F, H and D be elements of an algebra over a field of characteristic zero. Assume F is a
unit commuting with H, F² − HF + 127 = 0 and 24576(1 − D) = H²(H² − 64). Then anything
commuting with F² commutes with D. It need not commute with F.

From HF = F² + 127 one gets H²F² = (F² + 127)², which commutes with u. Since u also commutes
with F², cancelling the unit F² gives commutation with H², hence with D. -/

namespace Paper60.Level63.Hecke127Diamond

/-- The algebra version of the commutation criterion. -/
theorem commute_of_commute_frobenius_sq {K A : Type*} [Field K] [CharZero K] [Ring A]
    [Algebra K A] {F H D u : A} (hF : IsUnit F) (hFH : Commute F H)
    (hq : F ^ 2 - H * F + 127 = 0) (hD : (24576 : K) • (1 - D) = H ^ 2 * (H ^ 2 - 64))
    (hu : Commute u (F ^ 2)) : Commute u D := by
  have e0 : H * F = F ^ 2 + 127 := by
    have h : F ^ 2 + 127 - H * F = 0 := by
      rw [← hq]
      abel
    exact (sub_eq_zero.mp h).symm
  have hsq : H ^ 2 * F ^ 2 = (F ^ 2 + 127) ^ 2 := by
    rw [← hFH.symm.mul_pow, e0]
  have hprod : Commute u (H ^ 2 * F ^ 2) := by
    rw [hsq]
    exact (hu.add_right (Commute.ofNat_right u 127)).pow_right 2
  have hH2 : Commute u (H ^ 2) := by
    have h : u * H ^ 2 * F ^ 2 = H ^ 2 * u * F ^ 2 := by
      rw [mul_assoc, hprod.eq, mul_assoc, mul_assoc, hu.eq]
    exact (hF.pow 2).mul_left_inj.mp h
  have hpoly : Commute u ((24576 : K) • (1 - D)) := by
    rw [hD]
    exact hH2.mul_right (hH2.sub_right (Commute.ofNat_right u 64))
  have h1 : Commute u (1 - D) := by
    have h := hpoly.smul_right (24576 : K)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h
  simpa using (Commute.one_right u).sub_right h1

/-- The criterion on one vector space, in the form `CommuteGoal` of the handoff. -/
theorem commute_diamond_of_commute_frobenius_sq {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (F H D u : Module.End K V) (hF : IsUnit F)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0)
    (hD : (24576 : K) • (1 - D) = H ^ 2 * (H ^ 2 - 64)) (hu : Commute u (F ^ 2)) :
    Commute u D :=
  commute_of_commute_frobenius_sq hF hFH hq hD hu

end Paper60.Level63.Hecke127Diamond
