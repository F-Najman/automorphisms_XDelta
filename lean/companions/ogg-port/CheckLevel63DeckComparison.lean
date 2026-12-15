import CheckLevel63HeckeComparison
import CheckLevel63HeckeGeneric

/-! Proposition 9.1. Match the diamond on the arithmetic Fourier field
with the deck involution of the compact analytic double cover. The matrix
with lower-right entry 2 represents the nontrivial coset. -/

set_option autoImplicit false

namespace Paper60.Level63.HeckeTate

open ModularCurve Paper60.OggPort DeckCentral

local notation "ℚbar" => AlgebraicClosure ℚ

/-- The compact diamond of the matrix used in the Hecke calculation
is the deck involution used in Proposition 9.1. -/
theorem analyticDiamond_eq_deck :
    analyticDiamond 63 delta63 ⟨diamondSL, diamondSL_mem⟩ = deck :=
  diamond_eq_deck (Subgroup.mem_map_of_mem _ diamondSL_mem) diamondPSL_not_mem

/-- Every arithmetic diamond outside the index-two subgroup agrees with
the one labelled by the lower-right entry 2. -/
theorem diamondAutHBar_eq_diamondUnit (d : (ZMod 63)ˣ) (hd : d ∉ delta63) :
    diamondAutHBar 63 delta63 d = diamondAutHBar 63 delta63 diamondUnit := by
  change arithmeticDiamond 63 delta63 d = arithmeticDiamond 63 delta63 diamondUnit
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply (diamondAutHBar_eq_one_iff _).mpr
  rw [Subgroup.mul_mem_iff_of_index_two delta63_index, inv_mem_iff]
  exact iff_of_false hd diamondUnit_not_mem

/-- Under inverse pullback, the nontrivial diamond on the arithmetic
Fourier field corresponds to the actual analytic deck transformation. -/
theorem fourierAutEquiv_eq_deck (ι : ℚbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 63 delta63))
    (d : (ZMod 63)ˣ) (hd : d ∉ delta63) :
    fourierAutEquiv 63 delta63 ι hg (diamondAutHBar 63 delta63 d) = deck := by
  have hd₂ : gamma0UnitMap 63 ⟨diamondSL, diamondSL_mem⟩ = diamondUnit :=
    (Units.ext rfl : gamma0UnitMap 63 _ = CohCarrier.gamma0Units 63 _).trans gamma0Units_diamondSL
  rw [diamondAutHBar_eq_diamondUnit d hd, ← hd₂, fourierAutEquiv_diamond, analyticDiamond_eq_deck]

/-- Pullback itself gives the same field action since the diamond has
order two. This statement specifies the comparison on all functions. -/
theorem deck_descends (ι : ℚbar →ₐ[ℚ] ℂ) (d : (ZMod 63)ˣ) (hd : d ∉ delta63) :
    AnalyticAutDescends 63 delta63 ι deck (diamondAutHBar 63 delta63 d) := by
  have h := fourierAutEquiv_descends 63 delta63 ι (genera _ (.inl rfl)).1
    (diamondAutHBar 63 delta63 d)
  have he := pow_orderOf_eq_one (diamondAutHBar 63 delta63 d)
  rw [orderOf_diamondAutHBar d hd, pow_two] at he
  rw [fourierAutEquiv_eq_deck ι _ d hd, inv_eq_of_mul_eq_one_right he] at h
  exact h

#print axioms analyticDiamond_eq_deck
#print axioms diamondAutHBar_eq_diamondUnit
#print axioms fourierAutEquiv_eq_deck
#print axioms deck_descends

end Paper60.Level63.HeckeTate
