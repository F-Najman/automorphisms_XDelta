import Paper60.Yang37Unit
import Paper60.Yang37Support
import Paper60.Yang37Width

/-! # The orders predicted by the generalized eta product at level 37

The Bernoulli calculation includes the deleted row with numerator 1.
The growth bound at the other cusp family uses the vanishing exponent sum.
-/

namespace Paper60.Yang37

open Asymptotics TauCeti TauCeti.RiemannSurface
open TauCeti.AlgebraicGeometry WeilDivisor
open Subgroup.CompactifiedQuotient IndependentWork.GeneralizedEta
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups Real

set_option autoImplicit false
set_option maxHeartbeats 2400000

open Descent ClaudeWork.DescentModular

noncomputable def targetDivisor : UnitType → WeilDivisor (X delta37)
  | .bound => (21 : ℕ) • markedDifference .infinity false
  | .relation => markedDifference .infinity true - (5 : ℕ) • markedDifference .infinity false

variable (t : UnitType)

noncomputable def liftedDivisor :=
  divisorPullback (forget pmOne_le_delta37) (targetDivisor t)

private theorem second_coeff (i : I) :
    coeff (divisorPullback (forget pmOne_le_delta37) (markedDifference .infinity true))
      (upstairs .infinity i) =
      (if orbit 4 (g i) then 1 else 0) - (if orbit 1 (g i) then 1 else 0) := by
  classical
  rw [pullback_difference, coeff_sub, coeff_sum_ofPoint, coeff_sum_ofPoint]
  simp only [orbitPoints, Finset.mem_map_mk, orbitIndices, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rfl

theorem liftedDivisor_off (x : X (NormalizerLean.pmOne 37))
    (hx : ∀ i : I, x ≠ upstairs .infinity i) : coeff (liftedDivisor t) x = 0 := by
  classical
  have h (j : I) : x ∉ orbitPoints .infinity j := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
    exact hx i hi.symm
  have he (b : Bool) : coeff (divisorPullback (forget pmOne_le_delta37)
      (markedDifference .infinity b)) x = 0 := by
    rw [pullback_difference, coeff_sub, coeff_sum_ofPoint, coeff_sum_ofPoint,
      ite_eq_right (h _), ite_eq_right (h _), sub_zero]
  cases t <;> simp only [liftedDivisor, targetDivisor, map_nsmul, map_sub, coeff_nsmul,
    coeff_sub, he, mul_zero, sub_zero]

/-- The factor 444 is 12 times the level. -/
theorem signed_bernoulli (i : I) :
    bernoulliNumerator 37 (unitExponents t) (g i) =
      444 * coeff (liftedDivisor t) (upstairs .infinity i) := by
  have h := fourier_coeff i
  unfold fourierDifference at h
  cases t <;> simp only [liftedDivisor, targetDivisor, map_nsmul, map_sub, coeff_nsmul,
    coeff_sub, h, second_coeff] <;> clear h <;> revert i <;> decide +kernel

theorem etaUnit_marked_growth (i : I) :
    (fun τ : ℍ ↦ etaUnit t (cuspMatrix .infinity i • τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(2 * π * (coeff (liftedDivisor t)
        (upstairs .infinity i) : ℝ)) * τ.im) := by
  obtain ⟨n,k,_,_,hnk,_,_,hk,h⟩ :=
    etaProd_growth_at_cusp_gcd 37 (unitExponents t) (cuspMatrix .infinity i)
  have hk' : k = 37 := hk.trans (by change ((Int.gcd 37 37 : ℕ) : ℤ) = 37; decide)
  clear hk
  subst k
  have hn : n = 1 := by omega
  subst n
  apply h.congr (fun _ ↦ rfl)
  intro τ
  rw [one_mul, bernoulli_sum, show cuspMatrix .infinity i 0 0 = g i from rfl, signed_bernoulli]
  push_cast
  ring_nf

theorem etaUnit_bounded (γ : SL(2, ℤ)) (hc : ¬ (37 : ℤ) ∣ γ 1 0) :
    (fun τ : ℍ ↦ etaUnit t (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ) := by
  obtain ⟨n,k,_,hk,hnk,hdiv,_,h⟩ := etaProd_growth_at_cusp 37 (unitExponents t) γ
  have hd : k.natAbs ∣ 37 := by
    have hh := congrArg Int.natAbs hnk
    rw [Int.natAbs_mul] at hh
    exact ⟨n.natAbs, by rw [mul_comm]; exact hh.symm⟩
  have h1 : k = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hd with hh | hh
    · omega
    · exact (hc (by rwa [show (37 : ℤ) = k by omega])).elim
  subst k
  have hn : n = 37 := by omega
  subst n
  have he : bernoulliNumerator 37 (unitExponents t) (37 * γ 0 0) = 0 := by
    rw [show (37 : ℤ) * γ 0 0 = γ 0 0 * (37 : ℤ) by ring,
      ← bernoulliNumerator_mul_mod 37 (unitExponents t) (γ 0 0) 37]
    norm_num
    cases t <;> decide +kernel
  apply h.congr (fun _ ↦ rfl)
  intro τ
  rw [bernoulli_sum, he]
  simp

end Paper60.Yang37
