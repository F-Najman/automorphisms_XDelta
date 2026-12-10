import Paper60.Level63Order96
import Paper60.Level63SexticPackedBounds

/-! Proposition 9.1: the full biholomorphic automorphism count of the
exceptional intermediate modular curve at level 63. -/
namespace Paper60.Level63

/-- All biholomorphisms of the actual compactified quotient at the exceptional
conductor-21 subgroup of level 63: the full group has exactly 96 elements. -/
theorem card_coverAut_eq_96 : Nat.card CoverAut = 96 :=
  card_coverAut_eq_96_of_packedRemainderBounds QuotientPencil.Tower.packedRemainderBounds

/-- Exactly half of the automorphisms of the compact curve are nonmodular. -/
theorem card_nonmodularAut_eq_48 : Nat.card {u : CoverAut // ¬ Analytic.IsModular u} = 48 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun u : CoverAut ↦ Analytic.IsModular u))
  rw [Nat.card_sum, level63_modularAut_count, card_coverAut_eq_96] at h
  omega

/-- Genus nine, 96 automorphisms in total, and 48 modular automorphisms. -/
theorem analytic_level63Conclusion : Level63Conclusion := level63Conclusion_iff.mpr card_coverAut_eq_96

end Paper60.Level63
