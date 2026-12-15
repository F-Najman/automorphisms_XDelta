import Paper60.Row72Hecke.FormsModular
import Paper60.Row48Hecke.Cover
import Paper60.AutomorphismLiftingWork.Level72

/-! # The ramified double cover X_Δ(72) → X_Δ'(72), Table 1, row 34

Zero-based Table 1 row 34 is the genus-25 curve X for Δ = ⟨−1, 47⟩ = {1, 23, 25, 47, 49, 71}. The
base is the curve of row 35, Δ' = ⟨−1, 47, 37⟩, of genus nine, whose 192 automorphisms are all
modular (`Paper60.table1_row35_genus_full_aut`). The cover has degree two and is ramified at the
16 cusps over gcd(72, c) ∈ {2, 4, 6, 12, 18, 36}. As for row 23, fibres are diamond orbits
(`Row48Hecke.exists_deck_of_forget_eq`), ⟨37⟩ is the only nontrivial automorphism over the base
(`deck_eq`), and an automorphism commuting with ⟨37⟩ descends (`descends_of_commute`). -/

noncomputable section

namespace Paper60.Row72Hecke

open TauCeti TauCeti.RiemannSurface MeromorphicFunction MulAction CongruenceSubgroup
open Analytic ClaudeWork.DescentModular
open Yang37.Descent (Γ X K deck deck_over)
open Paper60.Row48Hecke (exists_deck_of_forget_eq)
open scoped MatrixGroups Manifold UpperHalfPlane

attribute [local instance] Yang37.Descent.compact

/-! ### The cover of row 34 -/

/-- The subgroup of Table 1, row 35: the base. -/
abbrev Db : Subgroup (ZMod 72)ˣ := L72.D72

theorem Da_le_Db : Da ≤ Db := L72a.Da_le_D72

theorem d37_mem_Db : d37 ∈ Db := L72.mem_D72_iff.mpr (by decide +kernel)

theorem d37_not_mem_Da : d37 ∉ Da := fun h ↦ by
  have := L72a.mem_Da_iff.mp h
  revert this
  decide +kernel

/-- A matrix of Γ₀(72) with lower-right entry 37. -/
def b37 : Gamma0 72 := (Gamma0Map_toHomUnits_surjective (N := 72) d37).choose

theorem b37_spec : gamma0UnitMap 72 b37 = d37 :=
  (Gamma0Map_toHomUnits_surjective (N := 72) d37).choose_spec

theorem b37_mem_Db : (b37 : SL(2, ℤ)) ∈ gammaDelta 72 Db :=
  Subgroup.mem_map.mpr ⟨b37, by rw [Subgroup.mem_comap, b37_spec]; exact d37_mem_Db, rfl⟩

theorem b37_not_mem_Da : (b37 : SL(2, ℤ)) ∉ gammaDelta 72 Da := by
  intro hb
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hb
  have hxb : x = b37 := Subtype.ext he
  rw [Subgroup.mem_comap, hxb, b37_spec] at hx
  exact d37_not_mem_Da hx

/-- The projective image of `b37` in Γ_Δ'(72). -/
def g37 : Γ Db := ⟨sl2zToPSL2R (b37 : SL(2, ℤ)), Subgroup.mem_map_of_mem _ b37_mem_Db⟩

/-- The deck involution ⟨37⟩ of X over the base. -/
def deck37 : Aut (gammaDelta 72 Da) := deck Da g37

theorem forget_deck37 (x : X Da) : forget Da_le_Db (deck37 x) = forget Da_le_Db x :=
  deck_over Da_le_Db g37 x

theorem g37_not_mem : (g37 : PSL(2, ℝ)) ∉ Γ Da := fun h ↦ b37_not_mem_Da (L72a.mem_of_map_mem h)

private theorem relIndex_two : (Γ Da).relIndex (Γ Db) = 2 := by
  have hh := (gammaDelta 72 Da).relIndex_map_sl2zToPSL2R
  rw [L72a.H_withCenter, L72a.H_index] at hh
  have hg := (gammaDelta 72 Db).relIndex_map_sl2zToPSL2R
  rw [L72.H_withCenter, L72.H_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex (Γ Da) (Γ Db) psl2zToPSL2R.range
    (projectiveGroup_mono Da_le_Db) (gammaDelta 72 Db).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  change (Γ Da).relIndex psl2zToPSL2R.range = 576 at hh
  change (Γ Db).relIndex psl2zToPSL2R.range = 288 at hg
  rw [hg, hh] at hm
  generalize (Γ Da).relIndex (Γ Db) = r at hm ⊢
  omega

theorem deck_of_mem (k : Γ Db) (hk : (k : PSL(2, ℝ)) ∈ Γ Da) : deck Da k = 1 := by
  apply Diffeomorph.ext
  intro x
  have hn := Level37.map_le_normalizer 72 Da
    (Subgroup.map_mono (gammaDelta_le_gamma0 72 Db) k.property)
  have hD := Subgroup.conjAct_pointwise_smul_eq_self hn
  change Subgroup.compactifiedQuotientConj hD x = x
  rw [Subgroup.compactifiedQuotientConj_of_mem hk hD]
  rfl

theorem deck_eq_deck_iff (k k' : Γ Db) :
    deck Da k = deck Da k' ↔ ((k : PSL(2, ℝ)))⁻¹ * k' ∈ Γ Da := by
  unfold Yang37.Descent.deck
  rw [normalizerAut_eq_iff, QuotientGroup.eq]
  rfl

theorem deck37_ne_one : deck37 ≠ 1 := by
  intro h
  have h1 : deck Da g37 = deck Da (1 : Γ Db) := h.trans (deck_of_mem 1 (Γ Da).one_mem).symm
  rw [deck_eq_deck_iff] at h1
  apply g37_not_mem
  simpa using (Γ Da).inv_mem h1

/-- Every projective diamond acts as the identity or as ⟨37⟩. -/
theorem deck_eq_one_or (g : Γ Db) : deck Da g = 1 ∨ deck Da g = deck37 := by
  have hidx : ((Γ Da).subgroupOf (Γ Db)).index = 2 := relIndex_two
  have hg37 : g37 ∉ (Γ Da).subgroupOf (Γ Db) := g37_not_mem
  by_cases hg : g ∈ (Γ Da).subgroupOf (Γ Db)
  · exact Or.inl (deck_of_mem g hg)
  · right
    rw [deck37, deck_eq_deck_iff]
    have hm := (Subgroup.mul_mem_iff_of_index_two hidx (a := g⁻¹) (b := g37)).mpr
      (iff_of_false (fun h ↦ hg (by simpa using ((Γ Da).subgroupOf (Γ Db)).inv_mem h)) hg37)
    exact hm

/-- **Fibres of X → X_Δ'(72).** -/
theorem fibre (x y : X Da) (he : forget Da_le_Db x = forget Da_le_Db y) :
    y = x ∨ y = deck37 x := by
  obtain ⟨g, hg⟩ := exists_deck_of_forget_eq Da_le_Db he.symm
  rcases deck_eq_one_or g with h1 | h13
  · left
    rw [← hg, h1]
    rfl
  · right
    rw [← hg, h13]

/-- An automorphism commuting with ⟨37⟩ descends to the base. -/
theorem descends_of_commute (u : Aut (gammaDelta 72 Da)) (hu : Commute u deck37) :
    ∃ v : Aut (gammaDelta 72 Db), ∀ x, forget Da_le_Db (u x) = v (forget Da_le_Db x) := by
  let f := forget Da_le_Db
  have hpres (w : Aut (gammaDelta 72 Da)) (hw : Commute w deck37) {x y : X Da}
      (he : f x = f y) : f (w x) = f (w y) := by
    rcases fibre x y he with rfl | rfl
    · rfl
    · have hc : w (deck37 x) = deck37 (w x) := DFunLike.congr_fun hw.eq x
      change forget Da_le_Db (w x) = forget Da_le_Db (w (deck37 x))
      rw [hc, forget_deck37]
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

/-- The automorphisms of the base are all modular (Table 1, row 35). -/
theorem base_modular (v : Aut (gammaDelta 72 Db)) : IsModular v :=
  (table1_row35_genus_full_aut).2.2 v

set_option maxHeartbeats 1000000 in
/-- **Table 1, row 34, conditional on centrality of ⟨37⟩.** -/
theorem row34_of_commute (hcomm : ∀ u : Aut (gammaDelta 72 Da), Commute u deck37) :
    Analytic.genus (gammaDelta 72 Da) = 25 ∧ Nat.card (Aut (gammaDelta 72 Da)) = 96 ∧
      ∀ u : Aut (gammaDelta 72 Da), IsModular u := by
  have hmod : ∀ u : Aut (gammaDelta 72 Da), IsModular u := fun u ↦ by
    obtain ⟨v, hv⟩ := descends_of_commute u (hcomm u)
    exact (isModular_iff_of_descends L72a.neg_one_mem_Da Da_le_Db u v hv).mpr (base_modular v)
  refine ⟨L72a.genus_H, ?_, hmod⟩
  have h := Paper60.table1_modularAutomorphisms (34 : Fin 42)
  have hc : Nat.card {u : Aut (gammaDelta 72 Da) // IsModular u} = 96 := h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-! ### Uniqueness of the deck involution -/

set_option maxHeartbeats 2000000 in
/-- An automorphism over the base is the identity or ⟨37⟩. -/
theorem deck_eq {d : Aut (gammaDelta 72 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) : d = deck37 := by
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
  let σ : {w : Aut (gammaDelta 72 Da) // ∀ x, π (w x) = π x} → (K Da ≃ₐ[K Db] K Da) :=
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
  let one : {w : Aut (gammaDelta 72 Da) // ∀ x, π (w x) = π x} := ⟨1, fun _ ↦ rfl⟩
  let dd : {w : Aut (gammaDelta 72 Da) // ∀ x, π (w x) = π x} := ⟨deck37, forget_deck37⟩
  let d' : {w : Aut (gammaDelta 72 Da) // ∀ x, π (w x) = π x} := ⟨d, hd⟩
  have hne1 : dd ≠ one := fun h ↦ deck37_ne_one (congrArg Subtype.val h)
  by_contra hdd
  have hne2 : d' ≠ one := fun h ↦ hd1 (congrArg Subtype.val h)
  have hne3 : d' ≠ dd := fun h ↦ hdd (congrArg Subtype.val h)
  have := Finite.of_injective σ hi
  let _ := Fintype.ofFinite {w : Aut (gammaDelta 72 Da) // ∀ x, π (w x) = π x}
  have h3 : 3 ≤ Nat.card {w : Aut (gammaDelta 72 Da) // ∀ x, π (w x) = π x} := by
    have : ({one, dd, d'} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1.symm, hne2.symm⟩
    rw [← this, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have := Nat.card_le_card_of_injective σ hi
  omega

end Paper60.Row72Hecke

#print axioms Paper60.Row72Hecke.descends_of_commute
#print axioms Paper60.Row72Hecke.row34_of_commute
#print axioms Paper60.Row72Hecke.deck_eq
