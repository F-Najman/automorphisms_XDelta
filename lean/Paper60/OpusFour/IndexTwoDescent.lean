import Paper60.Row48Hecke.Cover
import Paper60.SectionEight.DiamondCovers

/-! # Descent through an index-two diamond cover, for any level

Let `D ≤ (ℤ/N)ˣ` have index two and contain `−1`, and let `d ∉ D`. The forgetful map
`X_D(N) → X₀(N)` has degree two; it may be ramified (at cusps or elliptic points). This file proves,
for every such `N` and `D`, the steps that `Table1Row21/Cover.lean` and its ports prove one level at a
time:

* `deckOf_ne_one`, `deck_eq_one_or`: every projective diamond acts as `1` or as the involution
  `deckOf D d` induced by a matrix of `Γ₀(N)` with lower-right entry `d`;
* `fibre`: the fibres of the forgetful map are the orbits of `deckOf D d`;
* `descends_of_commute`: an automorphism commuting with `deckOf D d` descends to `X₀(N)`;
* `all_modular_of_commute`: if every automorphism commutes with `deckOf D d` and every automorphism
  of `X₀(N)` is modular, every automorphism of `X_D(N)` is modular;
* `deck_eq`: a nontrivial automorphism over `X₀(N)` is `deckOf D d`. -/

noncomputable section

namespace Paper60.OpusFour.IndexTwoDescent

open TauCeti TauCeti.RiemannSurface MeromorphicFunction MulAction CongruenceSubgroup
open Analytic ClaudeWork.DescentModular
open Yang37.Descent (Γ X K deck deck_over)
open Paper60.Row48Hecke (exists_deck_of_forget_eq)
open Paper60.SectionEight
open scoped MatrixGroups Manifold UpperHalfPlane

attribute [local instance] Yang37.Descent.compact

variable {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}

omit [NeZero N] in
theorem le_top' : D ≤ ⊤ := le_top

omit [NeZero N] in
/-- An element of `SL₂(ℤ)` whose projective image lies in `Γ_D(N)` lies in `Γ_D(N)`. -/
theorem mem_of_map_mem (hs : (-1 : (ZMod N)ˣ) ∈ D) {g : SL(2, ℤ)}
    (h : sl2zToPSL2R g ∈ (gammaDelta N D).map sl2zToPSL2R) : g ∈ gammaDelta N D := by
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp h
  have hker : k⁻¹ * g ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [sl2zToPSL2R_ker] at hker
  have hc : Subgroup.center SL(2, ℤ) ≤ gammaDelta N D :=
    Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff N D).mpr hs)
  have := (gammaDelta N D).mul_mem hk (hc hker)
  simpa using this

theorem relIndex_two (hs : (-1 : (ZMod N)ˣ) ∈ D) (hΔ : D.index = 2) :
    (Γ D).relIndex (Γ (⊤ : Subgroup (ZMod N)ˣ)) = 2 := by
  have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta N D))
    (projectiveGroup (gammaDelta N ⊤)) psl2zToPSL2R.range
    (projectiveGroup_mono (le_top : D ≤ ⊤))
    (gammaDelta N ⊤).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [DiamondCovers.projective_index N ⊤ (Subgroup.mem_top _),
    DiamondCovers.projective_index N D hs, Subgroup.index_top, one_mul, hΔ] at hm
  exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos hm

/-- A matrix of `Γ₀(N)` with lower-right entry `d`. -/
def bOf (d : (ZMod N)ˣ) : Gamma0 N := (Gamma0Map_toHomUnits_surjective (N := N) d).choose

omit [NeZero N] in
theorem bOf_spec (d : (ZMod N)ˣ) : gamma0UnitMap N (bOf d) = d :=
  (Gamma0Map_toHomUnits_surjective (N := N) d).choose_spec

omit [NeZero N] in
theorem bOf_mem_top (d : (ZMod N)ˣ) : (bOf d : SL(2, ℤ)) ∈ gammaDelta N ⊤ :=
  Subgroup.mem_map.mpr ⟨bOf d, by rw [Subgroup.mem_comap, bOf_spec]; exact Subgroup.mem_top _, rfl⟩

omit [NeZero N] in
theorem bOf_not_mem {d : (ZMod N)ˣ} (hd : d ∉ D) : (bOf d : SL(2, ℤ)) ∉ gammaDelta N D := by
  intro hb
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hb
  have hxb : x = bOf d := Subtype.ext he
  rw [Subgroup.mem_comap, hxb, bOf_spec] at hx
  exact hd hx

/-- The projective image of `bOf d` in `Γ₀(N)`. -/
def gOf (d : (ZMod N)ˣ) : Γ (⊤ : Subgroup (ZMod N)ˣ) :=
  ⟨sl2zToPSL2R (bOf d : SL(2, ℤ)), Subgroup.mem_map_of_mem _ (bOf_mem_top d)⟩

variable (D) in
/-- The deck transformation `⟨d⟩` of `X_D(N)` over `X₀(N)`. -/
def deckOf (d : (ZMod N)ˣ) : Aut (gammaDelta N D) := deck D (gOf d)

theorem forget_deckOf (d : (ZMod N)ˣ) (x : X D) :
    forget le_top' (deckOf D d x) = forget le_top' x :=
  deck_over le_top' (gOf d) x

omit [NeZero N] in
theorem gOf_not_mem (hs : (-1 : (ZMod N)ˣ) ∈ D) {d : (ZMod N)ˣ} (hd : d ∉ D) :
    (gOf d : PSL(2, ℝ)) ∉ Γ D := fun h ↦ bOf_not_mem hd (mem_of_map_mem hs h)

omit [NeZero N] in
theorem deck_of_mem (k : Γ (⊤ : Subgroup (ZMod N)ˣ)) (hk : (k : PSL(2, ℝ)) ∈ Γ D) :
    deck D k = 1 := by
  apply Diffeomorph.ext
  intro x
  have hn := Level37.map_le_normalizer N D
    (Subgroup.map_mono (gammaDelta_le_gamma0 N ⊤) k.property)
  have hD := Subgroup.conjAct_pointwise_smul_eq_self hn
  change Subgroup.compactifiedQuotientConj hD x = x
  rw [Subgroup.compactifiedQuotientConj_of_mem hk hD]
  rfl

omit [NeZero N] in
theorem deck_eq_deck_iff (k k' : Γ (⊤ : Subgroup (ZMod N)ˣ)) :
    deck D k = deck D k' ↔ ((k : PSL(2, ℝ)))⁻¹ * k' ∈ Γ D := by
  unfold Yang37.Descent.deck
  rw [normalizerAut_eq_iff, QuotientGroup.eq]
  rfl

omit [NeZero N] in
theorem deckOf_ne_one (hs : (-1 : (ZMod N)ˣ) ∈ D) {d : (ZMod N)ˣ} (hd : d ∉ D) :
    deckOf D d ≠ 1 := by
  intro h
  have h1 : deck D (gOf d) = deck D (1 : Γ (⊤ : Subgroup (ZMod N)ˣ)) :=
    h.trans (deck_of_mem 1 (Γ D).one_mem).symm
  rw [deck_eq_deck_iff] at h1
  apply gOf_not_mem hs hd
  simpa using (Γ D).inv_mem h1

/-- Every projective diamond acts as the identity or as `⟨d⟩`. -/
theorem deck_eq_one_or (hs : (-1 : (ZMod N)ˣ) ∈ D) (hΔ : D.index = 2) {d : (ZMod N)ˣ}
    (hd : d ∉ D) (g : Γ (⊤ : Subgroup (ZMod N)ˣ)) : deck D g = 1 ∨ deck D g = deckOf D d := by
  have hidx : ((Γ D).subgroupOf (Γ (⊤ : Subgroup (ZMod N)ˣ))).index = 2 := relIndex_two hs hΔ
  have hgd : gOf d ∉ (Γ D).subgroupOf (Γ (⊤ : Subgroup (ZMod N)ˣ)) := gOf_not_mem hs hd
  by_cases hg : g ∈ (Γ D).subgroupOf (Γ (⊤ : Subgroup (ZMod N)ˣ))
  · exact Or.inl (deck_of_mem g hg)
  · right
    rw [deckOf, deck_eq_deck_iff]
    exact (Subgroup.mul_mem_iff_of_index_two hidx (a := g⁻¹) (b := gOf d)).mpr
      (iff_of_false (fun h ↦ hg (by simpa using
        ((Γ D).subgroupOf (Γ (⊤ : Subgroup (ZMod N)ˣ))).inv_mem h)) hgd)

/-- **Fibres of `X_D(N) → X₀(N)`.** -/
theorem fibre (hs : (-1 : (ZMod N)ˣ) ∈ D) (hΔ : D.index = 2) {d : (ZMod N)ˣ} (hd : d ∉ D)
    (x y : X D) (he : forget le_top' x = forget le_top' y) : y = x ∨ y = deckOf D d x := by
  obtain ⟨g, hg⟩ := exists_deck_of_forget_eq le_top' he.symm
  rcases deck_eq_one_or hs hΔ hd g with h1 | hdg
  · left
    rw [← hg, h1]
    rfl
  · right
    rw [← hg, hdg]

/-- **An automorphism commuting with `⟨d⟩` descends to `X₀(N)`.** -/
theorem descends_of_commute (hs : (-1 : (ZMod N)ˣ) ∈ D) (hΔ : D.index = 2) {d : (ZMod N)ˣ}
    (hd : d ∉ D) (u : Aut (gammaDelta N D)) (hu : Commute u (deckOf D d)) :
    ∃ v : Aut (gammaDelta N ⊤), ∀ x, forget le_top' (u x) = v (forget le_top' x) := by
  let f := forget (le_top' : D ≤ ⊤)
  have hpres (w : Aut (gammaDelta N D)) (hw : Commute w (deckOf D d)) {x y : X D}
      (he : f x = f y) : f (w x) = f (w y) := by
    rcases fibre hs hΔ hd x y he with rfl | rfl
    · rfl
    · have hc : w (deckOf D d x) = deckOf D d (w x) := DFunLike.congr_fun hw.eq x
      change forget le_top' (w x) = forget le_top' (w (deckOf D d x))
      rw [hc, forget_deckOf]
  have hnc : ∃ x y, (f ∘ u) x ≠ (f ∘ u) y := by
    obtain ⟨x, y, hxy⟩ := f.nonconstant
    exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
  let fu := FiniteHolomorphicMap.ofMDifferentiable
    (f.holomorphic.comp (u.mdifferentiable (by simp))) hnc
  have hcompat (x y : X D) : f x = f y ↔ fu x = fu y := by
    change f x = f y ↔ f (u x) = f (u y)
    refine ⟨hpres u hu, fun he ↦ ?_⟩
    have hh := hpres u⁻¹ hu.inv_left he
    simpa only [Diffeomorph.inv_apply, u.symm_apply_apply] using hh
  obtain ⟨v, hv, _⟩ := f.existsUnique_biholomorph_comp_eq fu hcompat
  exact ⟨v, fun x ↦ (congrFun hv x).symm⟩

/-- **Centrality of `⟨d⟩` and modularity of the base give modularity.** -/
theorem all_modular_of_commute (hs : (-1 : (ZMod N)ˣ) ∈ D) (hΔ : D.index = 2) {d : (ZMod N)ˣ}
    (hd : d ∉ D) (hbase : ∀ v : Aut (gammaDelta N ⊤), IsModular v)
    (hcomm : ∀ u : Aut (gammaDelta N D), Commute u (deckOf D d)) (u : Aut (gammaDelta N D)) :
    IsModular u := by
  obtain ⟨v, hv⟩ := descends_of_commute hs hΔ hd u (hcomm u)
  exact (isModular_iff_of_descends hs le_top' u v hv).mpr (hbase v)

set_option maxHeartbeats 2000000 in
/-- **An automorphism over `X₀(N)` is the identity or `⟨d⟩`.** -/
theorem deck_eq (hs : (-1 : (ZMod N)ˣ) ∈ D) (hΔ : D.index = 2) {d : (ZMod N)ˣ} (hd : d ∉ D)
    {e : Aut (gammaDelta N D)} (he : ∀ x, forget le_top' (e x) = forget le_top' x)
    (he1 : e ≠ 1) : e = deckOf D d := by
  classical
  let π := forget (le_top' : D ≤ ⊤)
  let : Algebra (K (⊤ : Subgroup (ZMod N)ˣ)) (K D) :=
    (comapₐ π π.holomorphic π.nonconstant).toRingHom.toAlgebra
  have hrank : Module.finrank (K (⊤ : Subgroup (ZMod N)ˣ)) (K D) = degree π :=
    finrank_meromorphicFunction_eq_degree π rfl
  have hdeg : degree π = 2 := by
    let := isFiniteRelIndex (le_top' : D ≤ ⊤)
    change degree (Subgroup.compactifiedQuotientMap (projectiveGroup_mono (le_top' : D ≤ ⊤))) = 2
    rw [Subgroup.degree_compactifiedQuotientMap]
    exact relIndex_two hs hΔ
  let : FiniteDimensional (K (⊤ : Subgroup (ZMod N)ˣ)) (K D) :=
    Module.finite_of_finrank_pos (by rw [hrank, hdeg]; norm_num)
  let σ : {w : Aut (gammaDelta N D) // ∀ x, π (w x) = π x} →
      (K D ≃ₐ[K (⊤ : Subgroup (ZMod N)ˣ)] K D) :=
    fun w => AlgEquiv.ofRingEquiv (f := (MeromorphicComparison.comapEquiv
      (X := X D) (Y := X D) w.val).toRingEquiv) (fun a =>
        MeromorphicFunction.ext (fun x => congrArg a (w.property x)))
  have hi : Function.Injective σ := by
    intro a b hab
    apply Subtype.ext
    apply (MeromorphicComparison.comapEquiv (X := X D) (Y := X D)).injective
    ext t : 1
    exact congrArg (fun e : K D ≃ₐ[K (⊤ : Subgroup (ZMod N)ˣ)] K D => e t) hab
  have hcard : Nat.card (K D ≃ₐ[K (⊤ : Subgroup (ZMod N)ˣ)] K D) ≤ 2 :=
    (Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le).trans_eq (hrank.trans hdeg)
  let one : {w : Aut (gammaDelta N D) // ∀ x, π (w x) = π x} := ⟨1, fun _ ↦ rfl⟩
  let dd : {w : Aut (gammaDelta N D) // ∀ x, π (w x) = π x} := ⟨deckOf D d, forget_deckOf d⟩
  let e' : {w : Aut (gammaDelta N D) // ∀ x, π (w x) = π x} := ⟨e, he⟩
  have hne1 : dd ≠ one := fun h ↦ deckOf_ne_one hs hd (congrArg Subtype.val h)
  by_contra hdd
  have hne2 : e' ≠ one := fun h ↦ he1 (congrArg Subtype.val h)
  have hne3 : e' ≠ dd := fun h ↦ hdd (congrArg Subtype.val h)
  have := Finite.of_injective σ hi
  let _ := Fintype.ofFinite {w : Aut (gammaDelta N D) // ∀ x, π (w x) = π x}
  have h3 : 3 ≤ Nat.card {w : Aut (gammaDelta N D) // ∀ x, π (w x) = π x} := by
    have : ({one, dd, e'} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1.symm, hne2.symm⟩
    rw [← this, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have := Nat.card_le_card_of_injective σ hi
  omega

end Paper60.OpusFour.IndexTwoDescent

#print axioms Paper60.OpusFour.IndexTwoDescent.deck_eq_one_or
#print axioms Paper60.OpusFour.IndexTwoDescent.fibre
#print axioms Paper60.OpusFour.IndexTwoDescent.descends_of_commute
#print axioms Paper60.OpusFour.IndexTwoDescent.all_modular_of_commute
#print axioms Paper60.OpusFour.IndexTwoDescent.deck_eq
