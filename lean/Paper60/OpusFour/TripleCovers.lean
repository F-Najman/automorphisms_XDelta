import Paper60.SectionEight.DiamondNormalizer
import Paper60.SectionEight.DiamondCovers
import Paper60.NearHurwitzWork.L28Genus
import Paper60.NearHurwitzWork.L54Genus
import Paper60.X0Batch.Genera
import Paper60.AutomorphismTables

/-! # The unramified triple covers of Table 1, rows 6 and 27

Rows 6 (`X_Δ(28)`, Δ = ⟨−1, 13, 15⟩, genus 4) and 27 (`X_Δ(54)`, Δ = ⟨−1, 35⟩, genus 10) have
index three in `(ℤ/N)ˣ` (`NearHurwitzWork.L28Genus`, `L54Genus`). The bases `X₀(28)` and `X₀(54)`
have genus 2 and 4, so Riemann–Hurwitz `2g − 2 = 3 (2g₀ − 2) + R` gives `R = 0`: the forgetful
maps are unramified coverings of degree three (`row6_cover`, `row27_cover`), and their deck groups
have order three and consist of modular automorphisms.

`all_modular_of_normal` is the general reduction: for an unramified diamond cover, if the deck
group is normal in `Aut(X_Δ(N))` and every automorphism of the base is modular, then every
automorphism of `X_Δ(N)` is modular (`DiamondDeck.descent`, `DiamondDeck.modular_iff`). The
row theorems then give the full orders 36 and 108 under these two hypotheses. Neither hypothesis
is proved here. -/

noncomputable section

namespace Paper60.OpusFour.TripleCovers

open TauCeti TauCeti.RiemannSurface Analytic ClaudeWork.DescentModular Yang37.Descent
open Paper60.SectionEight

/-- **Descent under normality.** -/
theorem all_modular_of_normal {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)
    (hs : (-1 : (ZMod N)ˣ) ∈ D) (hcov : IsCoveringMap (forget h))
    (hnorm : ∀ u : Aut (gammaDelta N D), u ∈ DiamondDeck.norm h)
    (hbase : ∀ v : Aut (gammaDelta N E), IsModular v) (u : Aut (gammaDelta N D)) :
    IsModular u :=
  (DiamondDeck.modular_iff h hcov hs ⟨u, hnorm u⟩).mpr (hbase _)

/-- The degree of a forgetful map to `X₀(N)` from an index-`d` diamond subgroup containing `−1`. -/
private theorem relIndex_top {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}
    (hs : (-1 : (ZMod N)ˣ) ∈ D) :
    (projectiveGroup (gammaDelta N D)).relIndex (projectiveGroup (gammaDelta N ⊤)) = D.index := by
  have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta N D))
    (projectiveGroup (gammaDelta N ⊤)) psl2zToPSL2R.range
    (projectiveGroup_mono (le_top : D ≤ ⊤))
    (gammaDelta N ⊤).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [DiamondCovers.projective_index N ⊤ (Subgroup.mem_top _),
    DiamondCovers.projective_index N D hs, Subgroup.index_top, one_mul] at hm
  exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos hm

/-- An unramified cover from Riemann–Hurwitz: `2g − 2 = d (2g₀ − 2)`. -/
private theorem cover_of_genus {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}
    (hs : (-1 : (ZMod N)ˣ) ∈ D) {d g g₀ : ℕ} (hd : D.index = d)
    (hg : Analytic.genus (gammaDelta N D) = g) (hg₀ : Analytic.genus (gammaDelta N ⊤) = g₀)
    (hRH : 2 * (g : ℤ) - 2 = d * (2 * (g₀ : ℤ) - 2)) :
    degree (forget (le_top : D ≤ ⊤)) = d ∧ IsCoveringMap (forget (le_top : D ≤ ⊤)) := by
  let := isFiniteRelIndex (le_top : D ≤ ⊤)
  have hr := relIndex_top hs
  have hdeg : degree (forget (le_top : D ≤ ⊤)) = d := by
    rw [show ⇑(forget (le_top : D ≤ ⊤)) =
      Subgroup.compactifiedQuotientMap (projectiveGroup_mono (le_top : D ≤ ⊤)) from rfl,
      Subgroup.degree_compactifiedQuotientMap]
    exact hr.trans hd
  refine ⟨hdeg, ?_⟩
  have hR := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono (le_top : D ≤ ⊤)) (gammaDelta N ⊤).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta N D) : ℤ) - 2 =
    ((projectiveGroup (gammaDelta N D)).relIndex (projectiveGroup (gammaDelta N ⊤)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta N ⊤) : ℤ) - 2) +
        ramificationDegree (forget (le_top : D ≤ ⊤)) at hR
  rw [hr, hd, hg, hg₀] at hR
  let := (gammaDelta N D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact (forget (le_top : D ≤ ⊤)).isCoveringMap_iff_ramificationDegree_eq_zero.mpr (by omega)

/-! ### Row 6: `X_Δ(28)` -/

open NearHurwitzWork.L28 in
/-- **Row 6: an unramified covering of `X₀(28)` of degree three.** -/
theorem row6_cover : degree (forget (le_top : D28 ≤ ⊤)) = 3 ∧
    IsCoveringMap (forget (le_top : D28 ≤ ⊤)) :=
  cover_of_genus neg_one_mem_D28 D28_index genus_H X0Batch.genus28 (by norm_num)

open NearHurwitzWork.L28 in
/-- The deck group of row 6 has order three, and its elements are modular. -/
theorem row6_deck : Nat.card (DiamondDeck.group (le_top : D28 ≤ ⊤)) = 3 ∧
    ∀ d ∈ DiamondDeck.group (le_top : D28 ≤ ⊤), IsModular d :=
  ⟨(DiamondDeck.card_group _ row6_cover.2).trans row6_cover.1,
    fun _ hd ↦ DiamondDeck.modular _ row6_cover.2 hd⟩

open NearHurwitzWork.L28 in
/-- **Row 6, conditional**: if the deck group is normal and every automorphism of `X₀(28)` is
modular, then `X_Δ(28)` has exactly 36 automorphisms, all modular. -/
theorem row6_of_normal (hnorm : ∀ u : Aut (gammaDelta 28 D28), u ∈ DiamondDeck.norm
      (le_top : D28 ≤ ⊤))
    (hbase : ∀ v : Aut (gammaDelta 28 ⊤), IsModular v) :
    Nat.card (Aut (gammaDelta 28 D28)) = 36 ∧ ∀ u : Aut (gammaDelta 28 D28), IsModular u := by
  have hmod : ∀ u : Aut (gammaDelta 28 D28), IsModular u :=
    all_modular_of_normal (le_top : D28 ≤ ⊤) neg_one_mem_D28 row6_cover.2 hnorm hbase
  refine ⟨?_, hmod⟩
  have hc : Nat.card {u : Aut (gammaDelta 28 D28) // IsModular u} = 36 := by
    have h := Paper60.table1_modularAutomorphisms (6 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-! ### Row 27: `X_Δ(54)` -/

open NearHurwitzWork.L54 in
/-- **Row 27: an unramified covering of `X₀(54)` of degree three.** -/
theorem row27_cover : degree (forget (le_top : D54 ≤ ⊤)) = 3 ∧
    IsCoveringMap (forget (le_top : D54 ≤ ⊤)) :=
  cover_of_genus neg_one_mem_D54 D54_index genus_H X0Batch.genus54 (by norm_num)

open NearHurwitzWork.L54 in
/-- The deck group of row 27 has order three, and its elements are modular. -/
theorem row27_deck : Nat.card (DiamondDeck.group (le_top : D54 ≤ ⊤)) = 3 ∧
    ∀ d ∈ DiamondDeck.group (le_top : D54 ≤ ⊤), IsModular d :=
  ⟨(DiamondDeck.card_group _ row27_cover.2).trans row27_cover.1,
    fun _ hd ↦ DiamondDeck.modular _ row27_cover.2 hd⟩

open NearHurwitzWork.L54 in
/-- **Row 27, conditional**: if the deck group is normal and every automorphism of `X₀(54)` is
modular, then `X_Δ(54)` has exactly 108 automorphisms, all modular. -/
theorem row27_of_normal (hnorm : ∀ u : Aut (gammaDelta 54 D54), u ∈ DiamondDeck.norm
      (le_top : D54 ≤ ⊤))
    (hbase : ∀ v : Aut (gammaDelta 54 ⊤), IsModular v) :
    Nat.card (Aut (gammaDelta 54 D54)) = 108 ∧ ∀ u : Aut (gammaDelta 54 D54), IsModular u := by
  have hmod : ∀ u : Aut (gammaDelta 54 D54), IsModular u :=
    all_modular_of_normal (le_top : D54 ≤ ⊤) neg_one_mem_D54 row27_cover.2 hnorm hbase
  refine ⟨?_, hmod⟩
  have hc : Nat.card {u : Aut (gammaDelta 54 D54) // IsModular u} = 108 := by
    have h := Paper60.table1_modularAutomorphisms (27 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

end Paper60.OpusFour.TripleCovers

#print axioms Paper60.OpusFour.TripleCovers.all_modular_of_normal
#print axioms Paper60.OpusFour.TripleCovers.row6_cover
#print axioms Paper60.OpusFour.TripleCovers.row6_deck
#print axioms Paper60.OpusFour.TripleCovers.row6_of_normal
#print axioms Paper60.OpusFour.TripleCovers.row27_cover
#print axioms Paper60.OpusFour.TripleCovers.row27_deck
#print axioms Paper60.OpusFour.TripleCovers.row27_of_normal
