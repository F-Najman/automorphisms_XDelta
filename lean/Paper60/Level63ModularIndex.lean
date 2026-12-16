import Paper60.ModularSubgroup
import Paper60.Level63CurveAutomorphisms

/-! # The modular subgroup and its index at level 63 -/

namespace Paper60.Level63

/-- Lagrange's theorem for the 48 modular automorphisms of the actual level-63 curve. -/
theorem forty_eight_dvd_card_coverAut : 48 ∣ Nat.card CoverAut := by
  have h := (Analytic.modularAutSubgroup (gammaDelta 63 delta63)).card_subgroup_dvd_card
  change Nat.card {u : CoverAut // Analytic.IsModular u} ∣ Nat.card CoverAut at h
  rwa [level63_modularAut_count] at h

/-- The order already reaches 96 and is a multiple of 48, so an upper bound strictly below
144 suffices to determine it exactly. -/
theorem card_coverAut_eq_96_iff_lt_144 : Nat.card CoverAut = 96 ↔ Nat.card CoverAut < 144 := by
  have hmin := curveAutomorphism_lower_bounds.1
  obtain ⟨m, hm⟩ := forty_eight_dvd_card_coverAut
  omega

theorem level63Conclusion_iff_card_lt_144 : Level63Conclusion ↔ Nat.card CoverAut < 144 :=
  level63Conclusion_iff.trans card_coverAut_eq_96_iff_lt_144

end Paper60.Level63
