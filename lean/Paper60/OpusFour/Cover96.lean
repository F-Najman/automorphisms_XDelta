import Paper60.Row96Hecke.Cover
import Paper60.X0Batch.Starter
import Paper60.IndependentWork.GenusEnumeration.Result
import Paper60.SectionEight.DiamondCovers

/-! # The degree-two map `X₀(96) → X₀(48)`

`Γ₀(96) ≤ Γ₀(48)` with projective relative index 2, so the natural map of compact curves
`proj : X₀(96) → X₀(48)` has degree two (`cover`). `X₀(96)` has genus 9
(`Row96Hecke.base_genus`) and `X₀(48)` genus 3 (`genus48`), so Riemann–Hurwitz
`2 · 9 − 2 = 2 (2 · 3 − 2) + R` gives ramification degree `R = 8`: the map is **ramified**
(it is not a covering map, `not_isCoveringMap`).

This is the first step of item X96a. The handoff's remark that the genera force no ramification
assumed genus 5 for the base; the base `X₀(48)` has genus 3. The deck involution and the lifting
subgroup are not treated here. -/

namespace Paper60.OpusFour.Cover96

open TauCeti TauCeti.RiemannSurface CongruenceSubgroup Paper60.Analytic
open scoped MatrixGroups

noncomputable section

theorem full_level (N : ℕ) : Gamma0 N = gammaDelta N ⊤ := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem le48 : gammaDelta 96 ⊤ ≤ gammaDelta 48 ⊤ := by
  rw [← full_level, ← full_level]
  intro g hg
  rw [Gamma0_mem] at hg ⊢
  have h96 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mp hg
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mpr (dvd_trans (by norm_num) h96)

/-- The projective groups of `Γ₀(96)` and `Γ₀(48)`. -/
abbrev Γ96 : Subgroup PSL(2, ℝ) := projectiveGroup (gammaDelta 96 ⊤)
abbrev Γ48 : Subgroup PSL(2, ℝ) := projectiveGroup (gammaDelta 48 ⊤)

theorem coverLe : Γ96 ≤ Γ48 := Subgroup.map_mono le48

theorem relIndex : Γ96.relIndex Γ48 = 2 := by
  have hm := Subgroup.relIndex_mul_relIndex Γ96 Γ48 psl2zToPSL2R.range coverLe
    (gammaDelta 48 ⊤).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [SectionEight.DiamondCovers.projective_index 96 ⊤ (Subgroup.mem_top _),
    SectionEight.DiamondCovers.projective_index 48 ⊤ (Subgroup.mem_top _)] at hm
  simp only [Subgroup.index_top, one_mul] at hm
  rw [(IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB 96).trans (by decide +kernel : _ = 192),
    (IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB 48).trans (by decide +kernel : _ = 96)]
    at hm
  omega

instance : Γ96.IsFiniteRelIndex Γ48 := ⟨by rw [relIndex]; decide⟩

/-- The natural map `X₀(96) → X₀(48)`. -/
def proj : FiniteHolomorphicMap (Analytic.Curve (gammaDelta 96 ⊤))
    (Analytic.Curve (gammaDelta 48 ⊤)) :=
  Fuchsian.compactifiedQuotientFiniteHolomorphicMap coverLe

theorem gamma0_index48 : (Gamma0 48).index = 96 :=
  (IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB 48).trans (by decide +kernel)

/-- **`X₀(48)` has genus 3.** -/
theorem genus48 : Analytic.genus (gammaDelta 48 ⊤) = 3 := by
  apply Paper60.X0Batch.genus_of_checks 48 3 96 0 0 12 gamma0_index48
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

/-- **`X₀(96) → X₀(48)` has degree two and ramification degree 8.** -/
theorem cover : degree proj = 2 ∧ ramificationDegree proj = 8 := by
  have hdeg : degree proj = 2 := by
    rw [show ⇑proj = Subgroup.compactifiedQuotientMap coverLe from rfl,
      Subgroup.degree_compactifiedQuotientMap]
    exact relIndex
  refine ⟨hdeg, ?_⟩
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    coverLe (gammaDelta 48 ⊤).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta 96 ⊤) : ℤ) - 2 =
    (Γ96.relIndex Γ48 : ℤ) * (2 * (Analytic.genus (gammaDelta 48 ⊤) : ℤ) - 2) +
      ramificationDegree proj at hRH
  rw [relIndex, show Analytic.genus (gammaDelta 96 ⊤) = 9 from Row96Hecke.base_genus,
    genus48] at hRH
  omega

/-- **The map is not a covering map.** -/
theorem not_isCoveringMap : ¬ IsCoveringMap proj := by
  let := (gammaDelta 96 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  rw [proj.isCoveringMap_iff_ramificationDegree_eq_zero, cover.2]
  decide

end

end Paper60.OpusFour.Cover96

#print axioms Paper60.OpusFour.Cover96.cover
#print axioms Paper60.OpusFour.Cover96.not_isCoveringMap
