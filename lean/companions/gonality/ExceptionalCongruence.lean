import ExceptionalSupersingularGroup
import AnalyticGonality

/-! The finite general-linear level used in the arithmetic model cuts out exactly
the signed congruence group used for the complex conductor-five curve. -/

namespace Paper60.ExceptionalSupersingular
open Matrix.SpecialLinearGroup CongruenceSubgroup ExceptionalCusps
open scoped MatrixGroups

theorem levelGroup_comap_SL :
    levelGroup.comap (mapGL (ZMod 630)) = gammaDelta 630 deltaFive := by
  ext g
  change ((g 1 0 : ZMod 630) = 0 ∧ reductionFive (g 1 1 : ZMod 630) ^ 2 = 1) ↔ _
  rw [mem_gammaDelta_entries_iff]
  constructor
  · rintro ⟨hc, hd⟩
    let x : Gamma0 630 := ⟨g, Gamma0_mem.mpr hc⟩
    exact ⟨hc, gamma0UnitMap 630 x, hd, rfl⟩
  · rintro ⟨hc, u, hu, he⟩
    change reductionFive (u : ZMod 630) ^ 2 = 1 at hu
    exact ⟨hc, he ▸ hu⟩

open TauCeti TauCeti.RiemannSurface GonalityBridge

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The good-prime estimate already rules out every degree at most 23 at index two. -/
theorem analytic_gonality_630 (Δ : Subgroup (ZMod 630)ˣ) (hs : (-1 : (ZMod 630)ˣ) ∈ Δ)
    (hi : Δ.index = 2) :
    24 ≤ gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta 630 Δ))) := by
  have H := goodPrime_gammaDelta 630 11 Δ hs (by decide)
  rw [hi, show Levels.psi 630 = 1728 by decide +kernel] at H
  norm_num at H
  by_contra! h
  have hu : gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta 630 Δ))) ≤ 23 := by omega
  have hu' : (gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta 630 Δ))) : ℚ) ≤ 23 := by exact_mod_cast hu
  linarith

theorem analytic_gonality_X0_exceptions :
    20 ≤ gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 1050))) ∧
    24 ≤ gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 1260))) := by
  have h₁ := goodPrime_X0 1050 11 (by decide)
  have h₂ := goodPrime_X0 1260 11 (by decide)
  rw [show Levels.psi 1050 = 2880 by decide +kernel] at h₁
  rw [show Levels.psi 1260 = 3456 by decide +kernel] at h₂
  norm_num at h₁ h₂
  constructor
  · by_contra! h
    have hu : gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 1050))) ≤ 19 := by omega
    have hh : (gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 1050))) : ℚ) ≤ 19 := by exact_mod_cast hu
    linarith
  · by_contra! h
    have hu : gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 1260))) ≤ 23 := by omega
    have hh : (gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 1260))) : ℚ) ≤ 23 := by exact_mod_cast hu
    linarith

end Paper60.ExceptionalSupersingular
