import Paper60.Table1Row22.FormsModular
import Paper60.Row48Hecke.Cover
import Paper60.X0Aut.Level48

/-! # The ramified double cover X_Δ(48) → X₀(48), Table 1, row 22

Zero-based Table 1 row 22 is the genus-7 curve X for Δ = ⟨−1, 25, 17, 31⟩ = ker (2/·). The base is
X₀(48), of genus three, whose 48 automorphisms are all modular (`Paper60.X0Aut.X0_48_full_aut`).
The cover has degree two and is ramified at the four cusps over gcd(48, c) ∈ {4, 12}. As for
row 23, fibres are diamond orbits (`Row48Hecke.exists_deck_of_forget_eq`), ⟨13⟩ is the only
nontrivial automorphism over the base (`deck_eq`), and an automorphism commuting with ⟨13⟩
descends (`descends_of_commute`). -/

noncomputable section

namespace Paper60.Table1Row22

open TauCeti TauCeti.RiemannSurface MeromorphicFunction MulAction CongruenceSubgroup
open Analytic ClaudeWork.DescentModular
open Yang37.Descent (Γ X K deck deck_over)
open Paper60.Row48Hecke (exists_deck_of_forget_eq)
open scoped MatrixGroups Manifold UpperHalfPlane

attribute [local instance] Yang37.Descent.compact

/-! ### The cover of row 22 -/

/-- The base: Γ₀(48). -/
abbrev Db : Subgroup (ZMod 48)ˣ := ⊤

theorem Da_le_Db : Da ≤ Db := le_top

theorem d13_mem_Db : d13 ∈ Db := Subgroup.mem_top _

theorem d13_not_mem_Da : d13 ∉ Da := fun h ↦ by
  have := L48.mem_Da_iff.mp h
  revert this
  decide +kernel

/-- A matrix of Γ₀(48) with lower-right entry 13. -/
def b13 : Gamma0 48 := (Gamma0Map_toHomUnits_surjective (N := 48) d13).choose

theorem b13_spec : gamma0UnitMap 48 b13 = d13 :=
  (Gamma0Map_toHomUnits_surjective (N := 48) d13).choose_spec

theorem b13_mem_Db : (b13 : SL(2, ℤ)) ∈ gammaDelta 48 Db :=
  Subgroup.mem_map.mpr ⟨b13, by rw [Subgroup.mem_comap, b13_spec]; exact d13_mem_Db, rfl⟩

theorem b13_not_mem_Da : (b13 : SL(2, ℤ)) ∉ gammaDelta 48 Da := by
  intro hb
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hb
  have hxb : x = b13 := Subtype.ext he
  rw [Subgroup.mem_comap, hxb, b13_spec] at hx
  exact d13_not_mem_Da hx

/-- The projective image of `b13` in Γ₀(48). -/
def g13 : Γ Db := ⟨sl2zToPSL2R (b13 : SL(2, ℤ)), Subgroup.mem_map_of_mem _ b13_mem_Db⟩

/-- The deck involution ⟨13⟩ of X over X₀(48). -/
def deck13 : Aut (gammaDelta 48 Da) := deck Da g13

theorem forget_deck13 (x : X Da) : forget Da_le_Db (deck13 x) = forget Da_le_Db x :=
  deck_over Da_le_Db g13 x

theorem g13_not_mem : (g13 : PSL(2, ℝ)) ∉ Γ Da := fun h ↦ b13_not_mem_Da (L48.mem_of_map_mem h)

private theorem relIndex_two : (Γ Da).relIndex (Γ Db) = 2 := by
  have h := L48.projectiveRelIndex
  change (Γ Da).relIndex ((gammaDelta 48 ⊤).map sl2zToPSL2R) = 2
  rw [Paper60.gammaDelta_top]
  exact h

theorem deck_of_mem (k : Γ Db) (hk : (k : PSL(2, ℝ)) ∈ Γ Da) : deck Da k = 1 := by
  apply Diffeomorph.ext
  intro x
  have hn := Level37.map_le_normalizer 48 Da
    (Subgroup.map_mono (gammaDelta_le_gamma0 48 Db) k.property)
  have hD := Subgroup.conjAct_pointwise_smul_eq_self hn
  change Subgroup.compactifiedQuotientConj hD x = x
  rw [Subgroup.compactifiedQuotientConj_of_mem hk hD]
  rfl

theorem deck_eq_deck_iff (k k' : Γ Db) :
    deck Da k = deck Da k' ↔ ((k : PSL(2, ℝ)))⁻¹ * k' ∈ Γ Da := by
  unfold Yang37.Descent.deck
  rw [normalizerAut_eq_iff, QuotientGroup.eq]
  rfl

theorem deck13_ne_one : deck13 ≠ 1 := by
  intro h
  have h1 : deck Da g13 = deck Da (1 : Γ Db) := h.trans (deck_of_mem 1 (Γ Da).one_mem).symm
  rw [deck_eq_deck_iff] at h1
  apply g13_not_mem
  simpa using (Γ Da).inv_mem h1

/-- Every projective diamond acts as the identity or as ⟨13⟩. -/
theorem deck_eq_one_or (g : Γ Db) : deck Da g = 1 ∨ deck Da g = deck13 := by
  have hidx : ((Γ Da).subgroupOf (Γ Db)).index = 2 := relIndex_two
  have hg13 : g13 ∉ (Γ Da).subgroupOf (Γ Db) := g13_not_mem
  by_cases hg : g ∈ (Γ Da).subgroupOf (Γ Db)
  · exact Or.inl (deck_of_mem g hg)
  · right
    rw [deck13, deck_eq_deck_iff]
    have hm := (Subgroup.mul_mem_iff_of_index_two hidx (a := g⁻¹) (b := g13)).mpr
      (iff_of_false (fun h ↦ hg (by simpa using ((Γ Da).subgroupOf (Γ Db)).inv_mem h)) hg13)
    exact hm

/-- **Fibres of X → X₀(48).** -/
theorem fibre (x y : X Da) (he : forget Da_le_Db x = forget Da_le_Db y) :
    y = x ∨ y = deck13 x := by
  obtain ⟨g, hg⟩ := exists_deck_of_forget_eq Da_le_Db he.symm
  rcases deck_eq_one_or g with h1 | h13
  · left
    rw [← hg, h1]
    rfl
  · right
    rw [← hg, h13]

/-- An automorphism commuting with ⟨13⟩ descends to X₀(48). -/
theorem descends_of_commute (u : Aut (gammaDelta 48 Da)) (hu : Commute u deck13) :
    ∃ v : Aut (gammaDelta 48 Db), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) := by
  let f := forget Da_le_Db
  have hpres (w : Aut (gammaDelta 48 Da)) (hw : Commute w deck13) {x y : X Da}
      (he : f x = f y) : f (w x) = f (w y) := by
    rcases fibre x y he with rfl | rfl
    · rfl
    · have hc : w (deck13 x) = deck13 (w x) := DFunLike.congr_fun hw.eq x
      change forget Da_le_Db (w x) = forget Da_le_Db (w (deck13 x))
      rw [hc, forget_deck13]
  have hnc : ∃ x y, (f ∘ u) x ≠ (f ∘ u) y := by
    obtain ⟨x, y, hxy⟩ := f.nonconstant
    exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
  let fu := FiniteHolomorphicMap.ofMDifferentiable
    (f.holomorphic.comp (u.mdifferentiable (by simp))) hnc
  have hcompat (x y : X Da) : f x = f y ↔ fu x = fu y := by
    change f x = f y ↔ f (u x) = f (u y)
    refine ⟨hpres u hu, fun he ↦ ?_⟩
    have hh := hpres u⁻¹ hu.inv_left he
    simpa only [Diffeomorph.inv_apply, u.symm_apply_apply] using hh
  obtain ⟨v, hv, _⟩ := f.existsUnique_biholomorph_comp_eq fu hcompat
  exact ⟨v, fun x ↦ (congrFun hv x).symm⟩

/-- The automorphisms of X₀(48) are all modular. -/
theorem base_modular (v : Aut (gammaDelta 48 Db)) : IsModular v :=
  Paper60.X0Aut.X0_48_full_aut.2.2 v

set_option maxHeartbeats 1000000 in
/-- **Table 1, row 22, conditional on centrality of ⟨13⟩.** -/
theorem row22_of_commute (hcomm : ∀ u : Aut (gammaDelta 48 Da), Commute u deck13) :
    Analytic.genus (gammaDelta 48 Da) = 7 ∧ Nat.card (Aut (gammaDelta 48 Da)) = 32 ∧
      ∀ u : Aut (gammaDelta 48 Da), IsModular u := by
  have hmod : ∀ u : Aut (gammaDelta 48 Da), IsModular u := fun u ↦ by
    obtain ⟨v, hv⟩ := descends_of_commute u (hcomm u)
    exact (isModular_iff_of_descends L48.neg_one_mem_Da Da_le_Db u v hv).mpr (base_modular v)
  refine ⟨L48.genus_H, ?_, hmod⟩
  have h := Paper60.table1_modularAutomorphisms (22 : Fin 42)
  have hc : Nat.card {u : Aut (gammaDelta 48 Da) // IsModular u} = 32 := h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-! ### Uniqueness of the deck involution -/

set_option maxHeartbeats 2000000 in
/-- An automorphism over X₀(48) is the identity or ⟨13⟩. -/
theorem deck_eq {d : Aut (gammaDelta 48 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) : d = deck13 := by
  classical
  let π := forget Da_le_Db
  let : Algebra (K Db) (K Da) := (comapₐ π π.holomorphic π.nonconstant).toRingHom.toAlgebra
  have hrank : Module.finrank (K Db) (K Da) = degree π :=
    finrank_meromorphicFunction_eq_degree π rfl
  have hdeg : degree π = 2 := by
    let := isFiniteRelIndex Da_le_Db
    change degree (Subgroup.compactifiedQuotientMap (projectiveGroup_mono Da_le_Db)) = 2
    rw [Subgroup.degree_compactifiedQuotientMap]
    exact relIndex_two
  let : FiniteDimensional (K Db) (K Da) :=
    Module.finite_of_finrank_pos (by rw [hrank, hdeg]; norm_num)
  let σ : {w : Aut (gammaDelta 48 Da) // ∀ x, π (w x) = π x} → (K Da ≃ₐ[K Db] K Da) :=
    fun w => AlgEquiv.ofRingEquiv (f := (MeromorphicComparison.comapEquiv
      (X := X Da) (Y := X Da) w.val).toRingEquiv) (fun a =>
        MeromorphicFunction.ext (fun x => congrArg a (w.property x)))
  have hi : Function.Injective σ := by
    intro a b hab
    apply Subtype.ext
    apply (MeromorphicComparison.comapEquiv (X := X Da) (Y := X Da)).injective
    ext t : 1
    exact congrArg (fun e : K Da ≃ₐ[K Db] K Da => e t) hab
  have hcard : Nat.card (K Da ≃ₐ[K Db] K Da) ≤ 2 :=
    (Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le).trans_eq (hrank.trans hdeg)
  let one : {w : Aut (gammaDelta 48 Da) // ∀ x, π (w x) = π x} := ⟨1, fun _ ↦ rfl⟩
  let dd : {w : Aut (gammaDelta 48 Da) // ∀ x, π (w x) = π x} := ⟨deck13, forget_deck13⟩
  let d' : {w : Aut (gammaDelta 48 Da) // ∀ x, π (w x) = π x} := ⟨d, hd⟩
  have hne1 : dd ≠ one := fun h ↦ deck13_ne_one (congrArg Subtype.val h)
  by_contra hdd
  have hne2 : d' ≠ one := fun h ↦ hd1 (congrArg Subtype.val h)
  have hne3 : d' ≠ dd := fun h ↦ hdd (congrArg Subtype.val h)
  have := Finite.of_injective σ hi
  let _ := Fintype.ofFinite {w : Aut (gammaDelta 48 Da) // ∀ x, π (w x) = π x}
  have h3 : 3 ≤ Nat.card {w : Aut (gammaDelta 48 Da) // ∀ x, π (w x) = π x} := by
    have : ({one, dd, d'} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1.symm, hne2.symm⟩
    rw [← this, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have := Nat.card_le_card_of_injective σ hi
  omega

end Paper60.Table1Row22

#print axioms Paper60.Table1Row22.descends_of_commute
#print axioms Paper60.Table1Row22.row22_of_commute
#print axioms Paper60.Table1Row22.deck_eq
