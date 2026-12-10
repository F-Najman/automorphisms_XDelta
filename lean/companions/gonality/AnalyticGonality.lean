import DeltaIndex
import PrimeScan
import Paper60.CompactCurve
import Paper63AnalyticGonality

/-! The good-prime estimate on the compact complex curves of paper 60 and its application
to the finite scan in Remark 7.3 of the working manuscript. -/

namespace Paper60.GonalityBridge

open CongruenceSubgroup TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

/-- The factor on the right is the index of the actual intermediate modular group in PSL₂(ℤ). -/
theorem goodPrime_gammaDelta (N p : ℕ) [NeZero N] [Fact p.Prime]
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hp : ¬ p ∣ N) :
    (((p : ℚ) - 1) / (12 * ((p : ℚ)^2 + 1))) * (Δ.index * Levels.psi N : ℕ) ≤
      (gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N Δ))) : ℚ) := by
  have h := Paper63.analytic_gonality_bound (gammaDelta N Δ)
    ((Gamma_le_Gamma1 N).trans (gamma1_le_gammaDelta N Δ)) (NeZero.pos N) hp
  rw [Theorem12.modularIndex_eq_withCenter, gammaDelta_withCenter_index_eq N Δ hs] at h
  exact h

theorem goodPrime_X0 (N p : ℕ) [NeZero N] [Fact p.Prime] (hp : ¬ p ∣ N) :
    (((p : ℚ) - 1) / (12 * ((p : ℚ)^2 + 1))) * Levels.psi N ≤
      (gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 N))) : ℚ) := by
  have h := Paper63.analytic_gonality_bound (Gamma0 N)
    ((Gamma_le_Gamma1 N).trans (Gamma1_le_Gamma0 N)) (NeZero.pos N) hp
  rw [Theorem12.modularIndex_eq_withCenter,
    Subgroup.withCenter_eq_self_iff.mpr (Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr
      (neg_one_mem_Gamma0 (N := N))), gamma0_index_eq] at h
  exact h

/-- Clear the positive denominator in the good-prime estimate at a fixed threshold. -/
theorem strict_of_pointCount {ell p D g : ℕ} (hp : p.Prime)
    (hcount : 24 * (ell + 1) * (p^2 + 1) < D * (p - 1))
    (h : (((p : ℚ) - 1) / (12 * ((p : ℚ)^2 + 1))) * D ≤ (g : ℚ)) :
    2 * (ell + 1) < g := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have arith : 24 * ((ell : ℚ) + 1) * ((p : ℚ)^2 + 1) <
      (D : ℚ) * ((p : ℚ) - 1) := by exact_mod_cast hcount
  have denom : 0 < 12 * ((p : ℚ)^2 + 1) := by positivity
  have strict : 2 * ((ell : ℚ) + 1) <
      (((p : ℚ) - 1) / (12 * ((p : ℚ)^2 + 1))) * D := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ denom]
    linarith only [arith]
  exact_mod_cast strict.trans_le h

theorem strict_X0_of_goodPrime {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (hscan : Levels.goodPrimeGonalityBound N p) :
    2 * (Levels.leastMissingPrime N + 1) <
      gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 N))) := by
  let : Fact p.Prime := ⟨hp⟩
  exact strict_of_pointCount hp hscan (goodPrime_X0 N p hpN)

/-- Every scan entry outside the six exceptional levels satisfies the strict geometric
gonality criterion, with the original least-missing-prime threshold. -/
theorem scan_X0_strict {N : ℕ} (hN : N ∈ Levels.scanX0Levels)
    (hex : N ∉ Levels.goodPrimeGonalityExceptions) :
    2 * (Levels.leastMissingPrime N + 1) <
      gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 N))) := by
  have hpos := ((Levels.mem_scanX0Levels_iff N).mp hN).1
  let : NeZero N := ⟨by omega⟩
  obtain ⟨p, hp, hpN, hscan⟩ := (Levels.exists_goodPrimeGonalityBound_iff hN).mpr hex
  exact strict_X0_of_goodPrime hp hpN hscan

end Paper60.GonalityBridge
