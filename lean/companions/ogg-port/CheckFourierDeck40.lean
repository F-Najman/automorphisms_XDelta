import CheckFourierForget
import Paper60.Row40Hecke.Result

/-! Section 8, Table 1, row 16. The arithmetic diamond labelled by 9
acts as the nontrivial deck transformation of the cover of row 17. -/

set_option autoImplicit false

namespace Paper60.Row40Hecke

open ModularCurve Paper60.OggPort Matrix.SpecialLinearGroup
open scoped MatrixGroups

local notation "ℚbar" => AlgebraicClosure ℚ

theorem row16_genus_ge_two : 2 ≤ Analytic.genus (gammaDelta 40 Da) := by
  rw [NearHurwitzWork.L40a.genus_H]
  decide

private theorem gamma9_projective_not_mem :
    sl2zToPSL2R gamma9 ∉ Analytic.projectiveGroup (gammaDelta 40 Da) := by
  rintro ⟨g, hg, he⟩
  have hk : g⁻¹ * gamma9 ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [sl2zToPSL2R_ker] at hk
  have hc : Subgroup.center SL(2, ℤ) ≤ gammaDelta 40 Da := center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 40 Da).mpr NearHurwitzWork.L40a.neg_one_mem_D40a)
  have h9 : gamma9 ∈ gammaDelta 40 Da := by simpa using mul_mem hg (hc hk)
  obtain ⟨_, u, hu, heq⟩ := mem_gammaDelta_iff.mp h9
  have hu9 : u = d9 := (Units.ext heq).trans gamma9_unit
  rw [hu9] at hu
  exact nine_mem_Db_not_mem_Da.2 hu

variable (ι : ℚbar →ₐ[ℚ] ℂ) (hg : 2 ≤ Analytic.genus (gammaDelta 40 Da))

local notation "δ" => fourierAutEquiv 40 Da ι hg (diamondAutHBar 40 Da d9)

/-- The lower-right entry 9 represents the arithmetic diamond under
the inverse-pullback comparison. -/
theorem fourierAutEquiv_d9 : δ = analyticDiamond 40 Da ⟨gamma9, gamma9_mem_gamma0⟩ := by
  have he : gamma0UnitMap 40 ⟨gamma9, gamma9_mem_gamma0⟩ = d9 := gamma9_unit
  rw [← he, fourierAutEquiv_diamond]

/-- The arithmetic diamond fixes the forgetful map to row 17. -/
theorem fourierAutEquiv_d9_mem : δ ∈ deckGroup := by
  rw [fourierAutEquiv_d9]
  exact Yang37.Descent.deck_over Da_le_Db
    ⟨sl2zToPSL2R gamma9, Subgroup.mem_map_of_mem _ gamma9_mem⟩

/-- The same diamond acts nontrivially on the genus-nine curve. -/
theorem fourierAutEquiv_d9_ne_one : δ ≠ 1 := by
  rw [fourierAutEquiv_d9]
  intro he
  have h1 : Analytic.normalizerAut (H := gammaDelta 40 Da) 1 = 1 :=
    Subgroup.CompactifiedQuotient.conjBiholomorph_one _
  have hq := (Analytic.normalizerAut_eq_iff (gammaDelta 40 Da)).mp (he.trans h1.symm)
  have hm := (QuotientGroup.eq_one_iff _).mp hq
  exact gamma9_projective_not_mem hm

#print axioms row16_genus_ge_two
#print axioms fourierAutEquiv_d9
#print axioms fourierAutEquiv_d9_mem
#print axioms fourierAutEquiv_d9_ne_one

end Paper60.Row40Hecke
