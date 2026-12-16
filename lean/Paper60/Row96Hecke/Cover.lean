import Paper60.SectionEight.DiamondNormalizer
import Paper60.SectionEight.DiamondCovers
import Paper60.NearHurwitzWork.Level96
import Paper60.X0Aut.ModularCount

/-! # The unramified double cover X_Δ(96) → X₀(96), Table 1, row 37

Zero-based Table 1 row 37 is the genus-17 curve X for Δ = ⟨−1, 43, 95⟩, the units with
(24/d) = 1. The base is X₀(96) (Δ′ = ⊤), of genus 9: index 192, no elliptic points, 16 cusps.
The forgetful map X → X₀(96) has degree two and is unramified because 2·17 − 2 = 2(2·9 − 2).
The diamond ⟨7⟩ represents the nontrivial coset, and ⟨5⟩ ∈ Δ.

* The deck group has order two, and its elements are modular.
* If the deck group is normal in Aut(X) (`hnormal`) and every automorphism of X₀(96) is modular
  (`hbase`), then X has exactly 128 analytic automorphisms, all modular. Neither hypothesis is
  proved here. -/

namespace Paper60.Row96Hecke

open Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface CongruenceSubgroup MulAction
open Paper60.Analytic Paper60.ClaudeWork.DescentModular Paper60.SectionEight
open scoped MatrixGroups

noncomputable section

/-- Table 1, zero-based row 37: Δ = ⟨−1, 43, 95⟩. -/
abbrev Da : Subgroup (ZMod 96)ˣ := NearHurwitzWork.L96.D96

/-- The base X₀(96). -/
abbrev Db : Subgroup (ZMod 96)ˣ := ⊤

theorem Da_le_Db : Da ≤ Db := le_top

/-- The diamond ⟨7⟩ represents the nontrivial coset, and ⟨5⟩ lies in Δ. -/
theorem seven_not_mem_Da_five_mem_Da :
    (ZMod.unitOfCoprime 7 (by decide) : (ZMod 96)ˣ) ∉ Da ∧
      (ZMod.unitOfCoprime 5 (by decide) : (ZMod 96)ˣ) ∈ Da := by
  rw [NearHurwitzWork.L96.mem_D96_iff, NearHurwitzWork.L96.mem_D96_iff]
  decide

/-! ### The genus of X₀(96) -/

private theorem residues_of_mem_base {g : SL(2, ℤ)} (hg : g ∈ gammaDelta 96 Db) :
    (((g 0 0 + g 1 1 : ℤ) : ZMod 96) - ((g 1 1 : ℤ) : ZMod 96)) * ((g 1 1 : ℤ) : ZMod 96) = 1 := by
  rw [gammaDelta_top] at hg
  have h1 : ((g 1 0 : ℤ) : ZMod 96) = 0 := Gamma0_mem.mp hg
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 96) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  rw [add_sub_cancel_right]
  exact hdet

private theorem base_ellipticTwo :
    Nat.card {q : orbitRel.Quotient ((gammaDelta 96 Db).map sl2zToPSL2R) UpperHalfPlane //
      cardStabilizerOnOrbit q = 2} = 0 := by
  apply (gammaDelta 96 Db).card_orderTwoElliptic_map_eq_zero
  intro γ h
  have h2 := residues_of_mem_base h
  rw [NearHurwitzWork.L96.trace_conj] at h2
  have hS : (ModularGroup.S 0 0 + ModularGroup.S 1 1 : ℤ) = 0 := by
    simp [ModularGroup.coe_S]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 96, (0 - d) * d = 1 → False := by decide +kernel
  exact check _ h2

private theorem base_ellipticThree :
    Nat.card {q : orbitRel.Quotient ((gammaDelta 96 Db).map sl2zToPSL2R) UpperHalfPlane //
      cardStabilizerOnOrbit q = 3} = 0 := by
  apply (gammaDelta 96 Db).card_orderThreeElliptic_map_eq_zero
  intro γ h
  have h2 := residues_of_mem_base h
  rw [NearHurwitzWork.L96.trace_conj] at h2
  have hS : ((ModularGroup.T⁻¹ * ModularGroup.S) 0 0 +
      (ModularGroup.T⁻¹ * ModularGroup.S) 1 1 : ℤ) = -1 := by
    simp only [coe_mul, ModularGroup.coe_T_inv, ModularGroup.coe_S]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 96, (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h2

/-- **X₀(96) has genus 9.** -/
theorem base_genus : Analytic.genus (gammaDelta 96 Db) = 9 := by
  have heq := (gammaDelta 96 Db).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  have hc : (gammaDelta 96 Db).withCenter = gammaDelta 96 Db :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
      ((neg_one_mem_gammaDelta_iff 96 Db).mpr (Subgroup.mem_top _)))
  rw [base_ellipticTwo, base_ellipticThree, hc] at heq
  change 12 * Analytic.genus (gammaDelta 96 Db) + 3 * 0 + 4 * 0 +
    6 * Nat.card ((gammaDelta 96 Db).map sl2zToPSL2R).CuspOrbit =
      12 + (gammaDelta 96 Db).index at heq
  have hcusp : Nat.card ((gammaDelta 96 Db).map sl2zToPSL2R).CuspOrbit = 16 := by
    rw [gammaDelta_top]
    exact NearHurwitzWork.L96.gamma0_cusps
  have hidx : (gammaDelta 96 Db).index = 192 := by
    rw [gammaDelta_top]
    exact NearHurwitzWork.L96.gamma0_index
  rw [hcusp, hidx] at heq
  linarith

/-! ### The cover and its deck group -/

/-- The forgetful map X → X₀(96) has degree two and is an unramified covering. -/
theorem cover : degree (forget Da_le_Db) = 2 ∧ IsCoveringMap (forget Da_le_Db) := by
  let := isFiniteRelIndex Da_le_Db
  have hneg : (-1 : (ZMod 96)ˣ) ∈ Da := NearHurwitzWork.L96.neg_one_mem_D96
  have hr : (projectiveGroup (gammaDelta 96 Da)).relIndex (projectiveGroup (gammaDelta 96 Db)) =
      2 := by
    have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta 96 Da))
      (projectiveGroup (gammaDelta 96 Db)) psl2zToPSL2R.range (projectiveGroup_mono Da_le_Db)
      (gammaDelta 96 Db).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    rw [DiamondCovers.projective_index 96 Db (Da_le_Db hneg), DiamondCovers.projective_index 96 Da hneg,
      NearHurwitzWork.L96.D96_index, Subgroup.index_top, one_mul] at hm
    exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos hm
  have hdeg : degree (forget Da_le_Db) = 2 := by
    rw [show ⇑(forget Da_le_Db) = Subgroup.compactifiedQuotientMap (projectiveGroup_mono Da_le_Db)
      from rfl, Subgroup.degree_compactifiedQuotientMap]
    exact hr
  refine ⟨hdeg, ?_⟩
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono Da_le_Db) (gammaDelta 96 Db).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta 96 Da) : ℤ) - 2 =
    ((projectiveGroup (gammaDelta 96 Da)).relIndex (projectiveGroup (gammaDelta 96 Db)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta 96 Db) : ℤ) - 2) + ramificationDegree (forget Da_le_Db) at hRH
  rw [hr, NearHurwitzWork.L96.genus_H, base_genus] at hRH
  let := (gammaDelta 96 Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact (forget Da_le_Db).isCoveringMap_iff_ramificationDegree_eq_zero.mpr (by omega)

/-- The deck group of X → X₀(96). -/
abbrev deckGroup := DiamondDeck.group Da_le_Db

/-- Its normalizer in Aut(X): the automorphisms that descend to X₀(96). -/
abbrev deckNormalizer := DiamondDeck.norm Da_le_Db

/-- The deck group has order two. -/
theorem card_deckGroup : Nat.card deckGroup = 2 :=
  (DiamondDeck.card_group _ cover.2).trans cover.1

/-- Every deck transformation comes from a projective diamond, and is modular. -/
theorem deck_modular {d : Aut (gammaDelta 96 Da)} (hd : d ∈ deckGroup) : IsModular d :=
  DiamondDeck.modular _ cover.2 hd

/-- An automorphism normalizing the deck group is modular when its image on X₀(96) is. -/
theorem deckNormalizer_modular (hbase : ∀ v : Aut (gammaDelta 96 Db), IsModular v)
    (u : deckNormalizer) : IsModular u.val :=
  (DiamondDeck.modular_iff _ cover.2 NearHurwitzWork.L96.neg_one_mem_D96 u).mpr (hbase _)

/-- **Table 1, row 37, conditional on normality of the deck group and on modularity of every
automorphism of X₀(96).** -/
theorem row37_of_normal (hnormal : deckGroup.Normal)
    (hbase : ∀ v : Aut (gammaDelta 96 Db), IsModular v) :
    Nat.card (Aut (gammaDelta 96 Da)) = 128 ∧ ∀ u : Aut (gammaDelta 96 Da), IsModular u := by
  have hnorm : deckNormalizer = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hnormal
  have hmod : ∀ u : Aut (gammaDelta 96 Da), IsModular u := fun u ↦
    deckNormalizer_modular hbase ⟨u, by rw [hnorm]; exact Subgroup.mem_top u⟩
  refine ⟨?_, hmod⟩
  rw [← NearHurwitzWork.L96.modular_card]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-- Preservation of the two-element fibres implies normality of the deck group. -/
theorem deckGroup_normal_of_fibres
    (hfib : ∀ (u : Aut (gammaDelta 96 Da)) (x y : Curve (gammaDelta 96 Da)),
      forget Da_le_Db x = forget Da_le_Db y → forget Da_le_Db (u x) = forget Da_le_Db (u y)) :
    deckGroup.Normal := by
  refine ⟨fun d hd u x ↦ ?_⟩
  change forget Da_le_Db (u (d (u.symm x))) = forget Da_le_Db x
  rw [hfib u (d (u.symm x)) (u.symm x) (hd (u.symm x)), u.apply_symm_apply]

end
end Paper60.Row96Hecke
