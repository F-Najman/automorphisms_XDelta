import Paper60.Level63ModularIndex
import Paper60.SectionEight.X1Descent
import Paper60.SectionEight.CentralIsomorphism

/-! # The unramified double covers of the two plane quartics at level 24

The two deck involutions have the same centralizer. They cannot be conjugate,
as conjugation would induce an isomorphism of the two quotient curves.
-/

namespace Paper60.SectionEight.CentralCovers24

open TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries Paper60.ClaudeWork.DescentModular
open Paper60.ClaudeWork.CorollaryX1 X1Covers X1Descent
open Paper60.IndependentWork.GenusEnumeration (maskSub index_maskSub twelve_mul_genus_maskSub)
open scoped MatrixGroups Manifold

noncomputable section

abbrev X := Curve (X1Group 24)
abbrev M := modularAutSubgroup (X1Group 24)

theorem pmOne_le_seven : NormalizerLean.pmOne 24 ≤ L24.D24 :=
  Subgroup.zpowers_le.mpr L24Genus.row1_neg_one

private theorem index_seven : L24.D24.index = 2 := L24Genus.row1_index

theorem genus_seven : Analytic.genus (gammaDelta 24 L24.D24) = 3 := by
  let D : Subgroup (ZMod 24)ˣ := maskSub 8519810 (by decide)
  have he : L24.D24 = D := by
    apply Subgroup.eq_of_index_dvd_index
    · change Subgroup.zpowers (-1) ⊔ Subgroup.zpowers (NormalizerLean.Table1.entries 1).unit₁ ⊔
        Subgroup.zpowers (NormalizerLean.Table1.entries 1).unit₂ ⊔
        Subgroup.zpowers (NormalizerLean.Table1.entries 1).unit₃ ≤ D
      refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
        apply Subgroup.zpowers_le.mpr <;>
        change (8519810 : ℕ).testBit ((_: (ZMod 24)ˣ) : ZMod 24).val = true <;> decide +kernel
    · rw [index_seven, show D = maskSub 8519810 (by decide) from rfl, index_maskSub]
      decide +kernel
  have h := twelve_mul_genus_maskSub (N := 24) 8519810 (by decide)
  change 12 * Analytic.genus (gammaDelta 24 D) + 0 + 0 + 72 = 108 at h
  rw [he]
  omega

theorem cover_seven :
    degree (forget pmOne_le_seven) = 2 ∧ IsCoveringMap (forget pmOne_le_seven) := by
  have hi : (NormalizerLean.pmOne 24).relIndex L24.D24 = 2 := by
    have h := Subgroup.relIndex_mul_index pmOne_le_seven
    rw [index_seven, NormalizerLean.index_pmOne (by decide : 3 ≤ 24)] at h
    have ht : Nat.totient 24 = 8 := by decide +kernel
    omega
  refine ⟨(degree_x1_forget 24 _ _).trans hi, x1_forget_isCoveringMap 24 _ _ ?_⟩
  rw [genus_x1_24, hi, genus_seven]
  norm_num

theorem modular_iff_descends_seven (u : X1Aut 24) :
    IsModular u ↔ Descends pmOne_le_seven u := by
  constructor
  · intro hu
    have hs : ∀ v : (ZMod 24)ˣ, v ^ 2 = 1 := by decide +kernel
    obtain ⟨v, _, h⟩ := exists_modular_descent pmOne_le_seven
      (normalizer_x1_le 24 (by decide) _ (fun v _ => hs v)) u hu
    exact ⟨v, h⟩
  · rintro ⟨v, hv⟩
    exact (isModular_iff_of_descends (Subgroup.mem_zpowers _) pmOne_le_seven u v hv).mpr
      (table1_row1_full_aut.2 v)

private theorem fiber {D : Subgroup (ZMod 24)ˣ} (hD : NormalizerLean.pmOne 24 ≤ D)
    (hcover : degree (forget hD) = 2 ∧ IsCoveringMap (forget hD))
    {d : X1Aut 24} (hfree : ∀ x, d x ≠ x) (hover : ∀ x, forget hD (d x) = forget hD x)
    (x y : X) : forget hD y = forget hD x ↔ y = x ∨ y = d x := by
  let := (X1Group 24).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let := (gammaDelta 24 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let f := forget hD
  have hram := f.isCoveringMap_iff_ramificationDegree_eq_zero.mp hcover.2
  have hbranches := f.branchValues_eq_empty_iff.mpr hram
  have hcard : (f ⁻¹' {f x}).ncard = 2 := by
    have hy : f x ∉ f.branchValues := by rw [hbranches]; exact Set.notMem_empty _
    rw [Set.ncard_eq_toFinset_card _ (f.finite_fiber _), (f.card_fiber_eq_degree_iff _).mpr hy]
    exact hcover.1
  have hfib : ({x, d x} : Set X) = f ⁻¹' {f x} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (f.finite_fiber (f x))
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact hover x
    · rw [Set.ncard_pair (hfree x).symm, hcard]
  change y ∈ f ⁻¹' {f x} ↔ _
  rw [← hfib, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The nonidentity deck transformations over the two distinct genus-three
intermediates are nonconjugate in the full group. Both have centralizer `M`. -/
theorem two_decks :
    ∃ d e : X1Aut 24, orderOf d = 2 ∧ orderOf e = 2 ∧
      (∀ x, forget pmOne_le_delta24 (d x) = forget pmOne_le_delta24 x) ∧
      (∀ x, forget pmOne_le_seven (e x) = forget pmOne_le_seven x) ∧
      Subgroup.centralizer {d} = M ∧ Subgroup.centralizer {e} = M ∧
      ∀ g : X1Aut 24, g * d * g⁻¹ ≠ e := by
  let := (X1Group 24).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  obtain ⟨d, hd, hdf, hdov, hdm⟩ := deck_involution_24
  obtain ⟨e, he, hef, heov, hem⟩ := exists_deck_involution pmOne_le_seven cover_seven.1 cover_seven.2
  refine ⟨d, e, hd, he, hdov, heov, ?_, ?_, ?_⟩
  · ext u
    exact Subgroup.mem_centralizer_singleton_iff.trans (hdm u).symm
  · ext u
    exact Subgroup.mem_centralizer_singleton_iff.trans
      ((hem u).symm.trans (modular_iff_descends_seven u).symm)
  intro g h
  have hge : ∀ y, g (d y) = e (g y) := fun y =>
    congrArg (fun u : X1Aut 24 => u y) (mul_inv_eq_iff_eq_mul.mp h)
  let f := forget pmOne_le_seven
  have hnc : ∃ x y, (f ∘ g) x ≠ (f ∘ g) y := by
    obtain ⟨x, y, hxy⟩ := f.nonconstant
    exact ⟨g.symm x, g.symm y, by simpa using hxy⟩
  let fg := FiniteHolomorphicMap.ofMDifferentiable
    (f.holomorphic.comp (g.mdifferentiable (by simp))) hnc
  have hcompat (x y : X) : forget pmOne_le_delta24 x = forget pmOne_le_delta24 y ↔
      fg x = fg y := by
    change _ ↔ forget pmOne_le_seven (g x) = forget pmOne_le_seven (g y)
    rw [fiber pmOne_le_delta24 cover_24 hdf hdov, fiber pmOne_le_seven cover_seven hef heov,
      ← hge]
    have hinj (a b : X) : g a = g b ↔ a = b := g.injective.eq_iff
    rw [hinj, hinj]
  obtain ⟨v, -, -⟩ := (forget pmOne_le_delta24).existsUnique_biholomorph_comp_eq fg hcompat
  exact CentralQuartics.not_isomorphic v

end

end Paper60.SectionEight.CentralCovers24
