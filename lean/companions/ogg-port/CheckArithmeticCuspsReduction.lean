import CheckArithmeticCuspsRational
import CheckGoodReduction

/-! # Reduction of the level-37 cusp differences

At every prime away from 37 the prime-to-characteristic part survives.
In particular, at 5, 11 and 13 the full order survives. At 3 and 7
this argument detects the complementary factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.OggAudit
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ

/-- Order is unchanged by good reduction for any class of order prime to ℓ. -/
theorem reduction_preserves_order (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ)
    (z : JH N Δ) (hz : ¬ ℓ ∣ addOrderOf z) :
    addOrderOf (reductionQExpModL A (CohCarrier.GammaH N Δ) z) = addOrderOf z := by
  let r : JH N Δ →+ _ := reductionQExpModL A (CohCarrier.GammaH N Δ)
  change addOrderOf (r z) = addOrderOf z
  apply Nat.dvd_antisymm (addOrderOf_map_dvd r z)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  apply reductionQExpModL_gammaH_injOn_nsmul_eq_zero N Δ hℓ A hA (addOrderOf z) hz
  · change addOrderOf z • (addOrderOf (r z) • z) = 0
    rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  · exact smul_zero _
  · change r (addOrderOf (r z) • z) = r 0
    rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

namespace Cusps37
open Paper60.Yang37

variable (ι : Qb →ₐ[ℚ] ℂ) (x y : ZeroFibre) (hne : x ≠ y)

local notation "z" => (rationalDifference ι x y : JH 37 delta37)
local notation "red" => fun A : ValuationSubring Qb =>
  reductionQExpModL A (CohCarrier.GammaH 37 delta37) z

include hne

theorem reduction_order {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 37) (h : ¬ ℓ ∣ 21)
    (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ) :
    addOrderOf (red A) = 21 := by
  have ho : addOrderOf z = 21 := (AddSubgroup.addOrderOf_coe _).trans (remark93_rational ι x y hne)
  exact (reduction_preserves_order 37 delta37 hℓ A hA z (by rwa [ho])).trans ho

theorem reduction_order_at_5_11_13 {ℓ : ℕ} [Fact ℓ.Prime] (h : ℓ = 5 ∨ ℓ = 11 ∨ ℓ = 13)
    (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ) :
    addOrderOf (red A) = 21 := by
  apply reduction_order ι x y hne _ _ A hA <;> rcases h with rfl | rfl | rfl <;> decide

theorem reduction_order_at_3_7 {ℓ : ℕ} [Fact ℓ.Prime] (h : ℓ = 3 ∨ ℓ = 7)
    (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ) :
    addOrderOf (ℓ • red A) = 21 / ℓ ∧ addOrderOf (red A) ∣ 21 := by
  have ho : addOrderOf z = 21 := (AddSubgroup.addOrderOf_coe _).trans (remark93_rational ι x y hne)
  let r : JH 37 delta37 →+ _ := reductionQExpModL A (CohCarrier.GammaH 37 delta37)
  change addOrderOf (ℓ • r z) = 21 / ℓ ∧ addOrderOf (r z) ∣ 21
  refine ⟨?_, ho ▸ addOrderOf_map_dvd r z⟩
  have hd : addOrderOf (ℓ • z) = 21 / ℓ := by
    rw [addOrderOf_nsmul' z (Fact.out : ℓ.Prime).ne_zero, ho]
    rcases h with rfl | rfl <;> decide
  rw [← map_nsmul]
  exact (reduction_preserves_order 37 delta37 (by rcases h with rfl | rfl <;> decide)
    A hA (ℓ • z) (by rw [hd]; rcases h with rfl | rfl <;> decide)).trans hd

#print axioms reduction_preserves_order
#print axioms reduction_order
#print axioms reduction_order_at_5_11_13
#print axioms reduction_order_at_3_7

end Cusps37
end
end Paper60.OggPort
