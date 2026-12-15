import Paper60.Row48Hecke.FormsModular
import Paper60.SectionEight.DiamondNormalizer
import Paper60.AutomorphismLiftingWork.Level48

/-! # The ramified double cover X_Δ(48) → X_Δ'(48), Table 1, row 23

Zero-based Table 1 row 23 is the genus-13 curve X for Δ = ⟨−1, 25, 47⟩ = {1, 23, 25, 47}. The
base is the curve of row 24, Δ' = ⟨−1, 37, 47⟩, of genus five, whose 96 automorphisms are all
modular (`Paper60.table1_row24_genus_full_aut`). The cover has degree two and is ramified at the
eight cusps over gcd(48, c) ∈ {4, 12}, so the covering-space arguments of `DiamondDeck` do not
apply. Instead:

* `exists_deck_of_forget_eq`: for any inclusion of diamond subgroups, two points with the same
  image differ by a projective diamond. This only uses the orbit description of the compactified
  quotients.
* `deck_eq`: the diamond ⟨13⟩ is the only nontrivial automorphism over the base, because the
  automorphisms over the base inject into the Galois group of the degree-two extension of
  function fields.
* `descends_of_commute`: an automorphism commuting with ⟨13⟩ preserves the fibres and descends.
* `row23_of_commute`: if every automorphism commutes with ⟨13⟩, X has exactly 64 automorphisms,
  all modular. -/

noncomputable section

namespace Paper60.Row48Hecke

open TauCeti TauCeti.RiemannSurface MeromorphicFunction MulAction CongruenceSubgroup
open Analytic ClaudeWork.DescentModular
open Yang37.Descent (Γ X K deck deck_over)
open scoped MatrixGroups Manifold UpperHalfPlane

attribute [local instance] Yang37.Descent.compact

/-! ### Fibres of diamond covers -/

section General

variable {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)

omit [NeZero N] in
private theorem deck_ofQuotient (g : Γ E) (z : ℍ) :
    deck D g (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' ((g : PSL(2, ℝ)) • z)) :=
  rfl

omit [NeZero N] in
private theorem deck_ofCusp (g : Γ E) (C : (Γ D).CuspOrbit) (c : OnePoint ℝ)
    (hc : (C : (Γ D).BoundaryOrbit) = Quotient.mk'' c) :
    ∃ C' : (Γ D).CuspOrbit, deck D g (.ofCusp C) = .ofCusp C' ∧
      (C' : (Γ D).BoundaryOrbit) = Quotient.mk'' ((g : PSL(2, ℝ)) • c) := by
  refine ⟨_, rfl, ?_⟩
  change Quotient.congr _ _ (C : (Γ D).BoundaryOrbit) = _
  rw [hc]
  rfl

/-- **Fibres of diamond covers are diamond orbits**, ramified or not. -/
theorem exists_deck_of_forget_eq {x y : X D} (he : forget h x = forget h y) :
    ∃ g : Γ E, deck D g y = x := by
  cases x with
  | ofQuotient p =>
    cases y with
    | ofQuotient q =>
      induction p using Quotient.inductionOn' with
      | h z =>
        induction q using Quotient.inductionOn' with
        | h w =>
          have h1 : (Quotient.mk'' z : orbitRel.Quotient (Γ E) ℍ) = Quotient.mk'' w := by
            have he' : (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) :
                (Γ E).CompactifiedQuotient) = .ofQuotient (Quotient.mk'' w) := he
            injection he'
          obtain ⟨γ, hγ⟩ := Quotient.exact h1
          refine ⟨γ, ?_⟩
          rw [deck_ofQuotient]
          congr 1
          exact congrArg Quotient.mk'' hγ
    | ofCusp C =>
      exfalso
      induction p using Quotient.inductionOn' with
      | h z =>
        have he' : (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) :
            (Γ E).CompactifiedQuotient) =
            .ofCusp (Subgroup.cuspOrbitMap (projectiveGroup_mono h) C) := he
        injection he'
  | ofCusp C =>
    cases y with
    | ofQuotient q =>
      exfalso
      induction q using Quotient.inductionOn' with
      | h z =>
        have he' : (Subgroup.CompactifiedQuotient.ofCusp
            (Subgroup.cuspOrbitMap (projectiveGroup_mono h) C) : (Γ E).CompactifiedQuotient) =
            .ofQuotient (Quotient.mk'' z) := he
        injection he'
    | ofCusp C' =>
      have h1 : Subgroup.cuspOrbitMap (projectiveGroup_mono h) C =
          Subgroup.cuspOrbitMap (projectiveGroup_mono h) C' := by
        have he' : (Subgroup.CompactifiedQuotient.ofCusp
            (Subgroup.cuspOrbitMap (projectiveGroup_mono h) C) : (Γ E).CompactifiedQuotient) =
            .ofCusp (Subgroup.cuspOrbitMap (projectiveGroup_mono h) C') := he
        injection he'
      obtain ⟨c, hc⟩ := Quotient.exists_rep (C : (Γ D).BoundaryOrbit)
      obtain ⟨c', hc'⟩ := Quotient.exists_rep (C' : (Γ D).BoundaryOrbit)
      have h2 := congrArg Subtype.val h1
      rw [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitMap_val, ← hc, ← hc'] at h2
      obtain ⟨γ, hγ⟩ := Quotient.exact h2
      refine ⟨γ, ?_⟩
      obtain ⟨C'', hC'', hv⟩ := deck_ofCusp γ C' c' hc'.symm
      rw [hC'']
      congr 1
      apply Subtype.ext
      rw [hv, ← hc]
      exact congrArg Quotient.mk'' hγ

end General

/-! ### The cover of row 23 -/

/-- The subgroup of Table 1, row 24: the base. -/
abbrev Db : Subgroup (ZMod 48)ˣ := L48.D48

theorem Da_le_Db : Da ≤ Db := L48a.Da_le_D48

theorem d13_mem_Db : d13 ∈ Db := L48.mem_D48_iff.mpr (by decide +kernel)

theorem d13_not_mem_Da : d13 ∉ Da := fun h ↦ by
  have := L48a.mem_Da_iff.mp h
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

/-- The projective image of `b13` in Γ_Δ'(48). -/
def g13 : Γ Db := ⟨sl2zToPSL2R (b13 : SL(2, ℤ)), Subgroup.mem_map_of_mem _ b13_mem_Db⟩

/-- The deck involution ⟨13⟩ of X over the base. -/
def deck13 : Aut (gammaDelta 48 Da) := deck Da g13

theorem forget_deck13 (x : X Da) : forget Da_le_Db (deck13 x) = forget Da_le_Db x :=
  deck_over Da_le_Db g13 x

theorem g13_not_mem : (g13 : PSL(2, ℝ)) ∉ Γ Da := fun h ↦ b13_not_mem_Da (L48a.mem_of_map_mem h)

private theorem relIndex_two : (Γ Da).relIndex (Γ Db) = 2 := by
  have hh := (gammaDelta 48 Da).relIndex_map_sl2zToPSL2R
  rw [L48a.H_withCenter, L48a.H_index] at hh
  have hg := (gammaDelta 48 Db).relIndex_map_sl2zToPSL2R
  rw [L48.H_withCenter, L48.H_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex (Γ Da) (Γ Db) psl2zToPSL2R.range
    (projectiveGroup_mono Da_le_Db) (gammaDelta 48 Db).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  change (Γ Da).relIndex psl2zToPSL2R.range = 384 at hh
  change (Γ Db).relIndex psl2zToPSL2R.range = 192 at hg
  rw [hg, hh] at hm
  omega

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

/-- **Fibres of X → X_Δ'(48).** -/
theorem fibre (x y : X Da) (he : forget Da_le_Db x = forget Da_le_Db y) :
    y = x ∨ y = deck13 x := by
  obtain ⟨g, hg⟩ := exists_deck_of_forget_eq Da_le_Db he.symm
  rcases deck_eq_one_or g with h1 | h13
  · left
    rw [← hg, h1]
    rfl
  · right
    rw [← hg, h13]

/-- An automorphism commuting with ⟨13⟩ descends to the base. -/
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

/-- The automorphisms of the base are all modular (Table 1, row 24). -/
theorem base_modular (v : Aut (gammaDelta 48 Db)) : IsModular v :=
  (table1_row24_genus_full_aut).2.2 v

/-- **Table 1, row 23, conditional on centrality of ⟨13⟩.** -/
theorem row23_of_commute (hcomm : ∀ u : Aut (gammaDelta 48 Da), Commute u deck13) :
    Analytic.genus (gammaDelta 48 Da) = 13 ∧ Nat.card (Aut (gammaDelta 48 Da)) = 64 ∧
      ∀ u : Aut (gammaDelta 48 Da), IsModular u := by
  have hmod : ∀ u : Aut (gammaDelta 48 Da), IsModular u := fun u ↦ by
    obtain ⟨v, hv⟩ := descends_of_commute u (hcomm u)
    exact (isModular_iff_of_descends L48a.neg_one_mem_Da Da_le_Db u v hv).mpr (base_modular v)
  refine ⟨L48a.genus_H, ?_, hmod⟩
  have h := Paper60.table1_modularAutomorphisms (23 : Fin 42)
  have hc : Nat.card {u : Aut (gammaDelta 48 Da) // IsModular u} = 64 := h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

/-! ### Uniqueness of the deck involution -/

/-- An automorphism over the base is the identity or ⟨13⟩. -/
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

end Paper60.Row48Hecke

#print axioms Paper60.Row48Hecke.exists_deck_of_forget_eq
#print axioms Paper60.Row48Hecke.descends_of_commute
#print axioms Paper60.Row48Hecke.row23_of_commute
#print axioms Paper60.Row48Hecke.deck_eq
