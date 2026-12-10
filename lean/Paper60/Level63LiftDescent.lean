import Paper60.Level63LiftComparison
import Paper60.ModularAutomorphisms
import TauCeti.Analysis.Complex.RiemannSurface.Descent
import TauCeti.Geometry.Diffeomorphism.Group

/-! Descent of automorphisms of the unramified exceptional double cover in Proposition 9.1. -/

namespace Paper60.Level63

open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

abbrev BaseAut := Analytic.Aut (CongruenceSubgroup.Gamma0 63)
abbrev CoverAut := Analytic.Aut (gammaDelta 63 delta63)

private instance : CompactSpace CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private def deckId : CurveLifts (1 : BaseAut) := ⟨1, fun _ => rfl⟩

private theorem existsUnique_deck_ne_one : ∃! v : CurveLifts (1 : BaseAut), v ≠ deckId :=
  (Nat.card_eq_two_iff' _).mp card_deck

/-- The nonidentity deck transformation of the actual level-63 map. -/
def deck : CoverAut := existsUnique_deck_ne_one.choose.val

theorem deck_over (x : CoverCurve) : level63Forgetful (deck x) = level63Forgetful x :=
  existsUnique_deck_ne_one.choose.property x

theorem deck_ne_one : deck ≠ 1 :=
  fun he => existsUnique_deck_ne_one.choose_spec.1 (Subtype.ext he)

theorem eq_deck_of_over_id {u : CoverAut} (h : ∀ x, level63Forgetful (u x) = level63Forgetful x)
    (hn : u ≠ 1) : u = deck := by
  let u' : CurveLifts (1 : BaseAut) := ⟨u, h⟩
  exact congrArg Subtype.val (existsUnique_deck_ne_one.choose_spec.2 u'
    (fun he => hn (congrArg Subtype.val he)))

open scoped MatrixGroups Pointwise

private noncomputable abbrev H := Analytic.projectiveGroup (gammaDelta 63 delta63)
private abbrev G := Analytic.projectiveGroup (CongruenceSubgroup.Gamma0 63)

private theorem level63_le : H ≤ G := Subgroup.map_mono (gammaDelta_le_gamma0 63 delta63)

private theorem level63_le_normalizer : G ≤ Subgroup.normalizer (H : Set PSL(2, ℝ)) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer level63_le).mp
    (Subgroup.normal_of_index_eq_two gammaDelta63_projectiveRelIndex)

/-- Every element in the nontrivial coset of the diamond group acts by the deck involution. -/
theorem diamond_eq_deck {g : PSL(2, ℝ)} (hg : g ∈ G) (hn : g ∉ H) :
    Analytic.normalizerAut (H := gammaDelta 63 delta63) ⟨g, level63_le_normalizer hg⟩ = deck := by
  let g' : Subgroup.normalizer (H : Set PSL(2, ℝ)) := ⟨g, level63_le_normalizer hg⟩
  have hH := Subgroup.conjAct_pointwise_smul_eq_self g'.property
  have hG := Subgroup.conjAct_pointwise_smul_eq_self (G.le_normalizer hg)
  apply eq_deck_of_over_id
  · intro x
    change Subgroup.compactifiedQuotientMap level63_le (Subgroup.compactifiedQuotientConj hH x) = _
    rw [Subgroup.compactifiedQuotientMap_compactifiedQuotientConj hH hG level63_le level63_le,
      Subgroup.compactifiedQuotientConj_of_mem hg hG]
    rfl
  · intro he
    have h1 : Analytic.normalizerAut (H := gammaDelta 63 delta63) 1 = 1 :=
      Subgroup.CompactifiedQuotient.conjBiholomorph_one _
    have hq := (Analytic.normalizerAut_eq_iff (gammaDelta 63 delta63)).mp (he.trans h1.symm)
    exact hn ((QuotientGroup.eq_one_iff g').mp hq)

theorem deck_isModular : Analytic.IsModular deck := by
  have hproper : ¬ G ≤ H := fun h =>
    (by decide : (2 : ℕ) ≠ 1) (gammaDelta63_projectiveRelIndex.symm.trans (Subgroup.relIndex_eq_one.mpr h))
  obtain ⟨g, hg, hn⟩ := IsConcreteLE.not_le_iff_exists.mp hproper
  exact ⟨⟨g, level63_le_normalizer hg⟩, diamond_eq_deck hg hn⟩

theorem deck_fixedPointFree (x : CoverCurve) : deck x ≠ x := by
  intro he
  apply deck_ne_one
  apply Diffeomorph.ext
  exact congrFun (level63Forgetful_isCoveringMap.eq_of_comp_eq deck.continuous continuous_id
    (funext deck_over) x he)

theorem in_same_fiber_iff (x y : CoverCurve) :
    level63Forgetful y = level63Forgetful x ↔ y = x ∨ y = deck x := by
  constructor
  · intro h
    let x' : {z // level63Forgetful z = level63Forgetful x} := ⟨x, rfl⟩
    let y' : {z // level63Forgetful z = level63Forgetful x} := ⟨y, h⟩
    let z' : {z // level63Forgetful z = level63Forgetful x} := ⟨deck x, deck_over x⟩
    by_cases hxy : y = x
    · exact Or.inl hxy
    · have he := (Nat.card_eq_two_iff' x').mp (level63Forgetful_card_fiber _)
      exact Or.inr (congrArg Subtype.val (he.unique
        (show y' ≠ x' from fun k => hxy (congrArg Subtype.val k))
        (show z' ≠ x' from fun k => deck_fixedPointFree x (congrArg Subtype.val k))))
  · rintro (rfl | rfl)
    · rfl
    · exact deck_over _

theorem deck_squared : deck * deck = 1 := by
  apply Diffeomorph.ext
  intro x
  rcases (in_same_fiber_iff x _).mp ((deck_over _).trans (deck_over x)) with h | h
  · exact h
  · exact (deck_fixedPointFree (deck x) h).elim

/-- A lift must commute with the involution, since it carries the other point of a fiber
to the other point of the image fiber. -/
theorem commutes_of_lifts (u : CoverAut) (a : BaseAut)
    (hu : ∀ x, level63Forgetful (u x) = a (level63Forgetful x)) : Commute u deck := by
  apply Diffeomorph.ext
  intro x
  have he : level63Forgetful (u (deck x)) = level63Forgetful (u x) := by
    rw [hu, hu, deck_over]
  exact ((in_same_fiber_iff _ _).mp he).resolve_left (u.injective.ne (deck_fixedPointFree x))

private theorem fiber_iff_of_commutes {u : CoverAut} (h : Commute u deck) (x y : CoverCurve) :
    level63Forgetful x = level63Forgetful y ↔
      level63Forgetful (u x) = level63Forgetful (u y) := by
  rw [in_same_fiber_iff, in_same_fiber_iff]
  have hc : u (deck y) = deck (u y) := DFunLike.congr_fun h.eq y
  rw [← hc]
  exact or_congr u.injective.eq_iff.symm u.injective.eq_iff.symm

/-- Every biholomorphism commuting with the deck involution descends uniquely. -/
theorem commutes_iff_existsUnique_descent (u : CoverAut) :
    Commute u deck ↔ ∃! a : BaseAut, ∀ x, level63Forgetful (u x) = a (level63Forgetful x) := by
  constructor
  · intro hu
    have hc : ∃ x y, (level63Forgetful ∘ u) x ≠ (level63Forgetful ∘ u) y := by
      obtain ⟨x, y, h⟩ := level63Forgetful.nonconstant
      exact ⟨u.symm x, u.symm y, by simpa using h⟩
    let f : FiniteHolomorphicMap CoverCurve BaseCurve := .ofMDifferentiable
      (level63Forgetful.holomorphic.comp (u.mdifferentiable (by simp))) hc
    obtain ⟨a, ha, huniq⟩ := level63Forgetful.existsUnique_biholomorph_comp_eq f
      (fiber_iff_of_commutes hu)
    exact ⟨a, fun x => (congrFun ha x).symm, fun b hb => huniq b (funext fun x => (hb x).symm)⟩
  · rintro ⟨a, ha, _⟩
    exact commutes_of_lifts u a ha

/-- The subgroup of all automorphisms admitting descent. -/
abbrev descending := Subgroup.centralizer ({deck} : Set CoverAut)

private theorem commutes_of_descending (u : descending) : Commute (u : CoverAut) deck := by
  exact Subgroup.mem_centralizer_singleton_iff.mp u.property

/-- The homomorphism from the deck centralizer to the base automorphism group. -/
def descentHom : descending →* BaseAut where
  toFun u := ((commutes_iff_existsUnique_descent _).mp (commutes_of_descending u)).choose
  map_one' := by
    symm
    apply ((commutes_iff_existsUnique_descent _).mp (commutes_of_descending 1)).choose_spec.2
    intro x
    rfl
  map_mul' u v := by
    symm
    apply ((commutes_iff_existsUnique_descent _).mp (commutes_of_descending (u * v))).choose_spec.2
    intro x
    change level63Forgetful (u.val (v.val x)) = _
    rw [((commutes_iff_existsUnique_descent _).mp (commutes_of_descending u)).choose_spec.1,
      ((commutes_iff_existsUnique_descent _).mp (commutes_of_descending v)).choose_spec.1]
    rfl

theorem descentHom_apply (u : descending) (x : CoverCurve) :
    level63Forgetful (u.val x) = descentHom u (level63Forgetful x) :=
  ((commutes_iff_existsUnique_descent _).mp (commutes_of_descending u)).choose_spec.1 x

theorem descentHom_eq_of_lifts (u : descending) (a : BaseAut)
    (h : ∀ x, level63Forgetful (u.val x) = a (level63Forgetful x)) :
    descentHom u = a := (((commutes_iff_existsUnique_descent _).mp
      (commutes_of_descending u)).choose_spec.2 a h).symm

/-- Every nonempty fiber of the descent homomorphism is the actual set of curve lifts. -/
def descentFiberEquiv (a : BaseAut) : {u : descending // descentHom u = a} ≃ CurveLifts a where
  toFun u := ⟨u.val.val, fun x => (descentHom_apply u.val x).trans
    (DFunLike.congr_fun u.property _)⟩
  invFun v :=
    let c : descending := ⟨v.val, Subgroup.mem_centralizer_singleton_iff.mpr
      (commutes_of_lifts _ _ v.property)⟩
    ⟨c, descentHom_eq_of_lifts c a v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_descentHom_ker : Nat.card descentHom.ker = 2 :=
  (Nat.card_congr (descentFiberEquiv 1)).trans card_deck

theorem mem_descentHom_range (a : BaseAut) : a ∈ descentHom.range ↔ Nonempty (CurveLifts a) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨descentFiberEquiv _ ⟨u, rfl⟩⟩
  · rintro ⟨v⟩
    obtain ⟨u, hu⟩ := (descentFiberEquiv a).symm v
    exact ⟨u, hu⟩

/-- Exact order formula for the subgroup of the upstairs group admitting descent. -/
theorem card_descending : Nat.card descending = 2 * Nat.card descentHom.range := by
  rw [← descentHom.ker.card_mul_index, card_descentHom_ker, Subgroup.index_ker]

/-- The centralizer modulo its two deck transformations is the liftable subgroup downstairs. -/
def quotientDeckEquiv : (descending ⧸ descentHom.ker) ≃* descentHom.range :=
  QuotientGroup.quotientKerEquivRange descentHom

theorem card_cover_le_of_central (h : ∀ u : CoverAut, Commute u deck)
    (hb : Finite BaseAut) : Nat.card CoverAut ≤ 2 * Nat.card BaseAut := by
  have ht : descending = ⊤ := (Subgroup.eq_top_iff' _).mpr fun u =>
    Subgroup.mem_centralizer_singleton_iff.mpr (h u)
  have he : Nat.card CoverAut = Nat.card descending := by rw [ht, Subgroup.card_top]
  rw [he, card_descending]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem card_cover_eq_of_central_of_all_lift (h : ∀ u : CoverAut, Commute u deck)
    (hlift : ∀ a : BaseAut, Nonempty (CurveLifts a)) :
    Nat.card CoverAut = 2 * Nat.card BaseAut := by
  have ht : descending = ⊤ := (Subgroup.eq_top_iff' _).mpr fun u =>
    Subgroup.mem_centralizer_singleton_iff.mpr (h u)
  have hr : descentHom.range = ⊤ := (Subgroup.eq_top_iff' _).mpr fun a =>
    (mem_descentHom_range a).mpr (hlift a)
  have he : Nat.card CoverAut = Nat.card descending := by rw [ht, Subgroup.card_top]
  rw [he, card_descending, hr, Subgroup.card_top]

/-- The quotient is the full base automorphism group precisely when every base automorphism lifts. -/
def quotientDeckEquivBase (hlift : ∀ a : BaseAut, Nonempty (CurveLifts a)) :
    (descending ⧸ descentHom.ker) ≃* BaseAut :=
  QuotientGroup.quotientKerEquivOfSurjective descentHom (fun a =>
    (mem_descentHom_range a).mpr (hlift a))

theorem card_cover_le_96_of_central (h : ∀ u : CoverAut, Commute u deck)
    (hbase : Nat.card BaseAut = 48) : Nat.card CoverAut ≤ 96 := by
  simpa only [hbase] using card_cover_le_of_central h (Nat.finite_of_card_ne_zero (by omega))

theorem card_cover_eq_96_of_central_of_all_lift (h : ∀ u : CoverAut, Commute u deck)
    (hbase : Nat.card BaseAut = 48) (hlift : ∀ a : BaseAut, Nonempty (CurveLifts a)) :
    Nat.card CoverAut = 96 := by
  rw [card_cover_eq_of_central_of_all_lift h hlift, hbase]

/-- Once all 48 base automorphisms lift, an independent finite upper bound of 96 upstairs
forces centrality of the diamond, as well as equality in the bound. -/
theorem central_and_card_of_upper_bound (hfinite : Finite CoverAut)
    (hbound : Nat.card CoverAut ≤ 96) (hbase : Nat.card BaseAut = 48)
    (hlift : ∀ a : BaseAut, Nonempty (CurveLifts a)) :
    (∀ u : CoverAut, Commute u deck) ∧ Nat.card CoverAut = 96 := by
  have hr : descentHom.range = ⊤ := (Subgroup.eq_top_iff' _).mpr fun a =>
    (mem_descentHom_range a).mpr (hlift a)
  have hcard : Nat.card descending = 96 := by
    rw [card_descending, hr, Subgroup.card_top, hbase]
  have hle : Nat.card descending ≤ Nat.card CoverAut :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hcard] at hle
  have heq := hbound.antisymm hle
  have hi := descending.card_mul_index
  rw [heq, hcard] at hi
  have ht := Subgroup.index_eq_one.mp (show descending.index = 1 by omega)
  exact ⟨fun u => Subgroup.mem_centralizer_singleton_iff.mp
    (show u ∈ descending by rw [ht]; exact Subgroup.mem_top _), heq⟩

/-- An injective specialization of upstairs automorphisms into a finite group of order 96
supplies the entire upper bound independently of characteristic-zero Jacobian descent. -/
theorem central_and_card_of_specialization {G : Type*} [Group G]
    (sp : CoverAut →* G) (hinj : Function.Injective sp) (hG : Nat.card G = 96)
    (hbase : Nat.card BaseAut = 48) (hlift : ∀ a : BaseAut, Nonempty (CurveLifts a)) :
    (∀ u : CoverAut, Commute u deck) ∧ Nat.card CoverAut = 96 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  apply central_and_card_of_upper_bound (Finite.of_injective _ hinj) _ hbase hlift
  exact (Nat.card_le_card_of_injective _ hinj).trans hG.le

end
end Paper60.Level63
