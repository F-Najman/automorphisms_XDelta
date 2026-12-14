import Paper60.Yang37Descent
import TauCeti.Geometry.Diffeomorphism.Group

/-! # Deck transformations of unramified diamond covers

The projective diamond classes give every deck transformation of a natural
unramified cover of compact analytic modular curves. They act freely and
transitively on every fibre.
-/

noncomputable section

namespace Paper60.SectionEight.DiamondDeck

open TauCeti TauCeti.RiemannSurface
open Analytic ClaudeWork.DescentModular Yang37.Descent
open scoped MatrixGroups Manifold

variable {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)

/-- The subgroup of analytic automorphisms preserving the forgetful map. -/
def group : Subgroup (Analytic.Aut (gammaDelta N D)) where
  carrier := {u | ∀ x, forget h (u x) = forget h x}
  one_mem' := fun _ => rfl
  mul_mem' {_ v} hu hv x := (hu (v x)).trans (hv x)
  inv_mem' {u} hu x := (hu (u.symm x)).symm.trans (congrArg (forget h) (u.apply_symm_apply x))

private abbrev Classes (D E : Subgroup (ZMod N)ˣ) := Γ E ⧸ (Γ D).subgroupOf (Γ E)

private theorem card_classes : Nat.card (Classes D E) = degree (forget h) := by
  let := isFiniteRelIndex h
  change Nat.card (Γ E ⧸ (Γ D).subgroupOf (Γ E)) =
    degree (Subgroup.compactifiedQuotientMap (projectiveGroup_mono h))
  rw [Subgroup.degree_compactifiedQuotientMap, ← Subgroup.index_eq_card]

private def ofClass (q : Classes D E) : group h :=
  ⟨deck D q.out, deck_over h q.out⟩

private theorem ofClass_injective : Function.Injective (ofClass h) := by
  intro a b hab
  have he := (normalizerAut_eq_iff (gammaDelta N D)).mp (congrArg Subtype.val hab)
  rw [QuotientGroup.eq] at he
  refine (Quotient.out_eq a).symm.trans (Eq.trans ?_ (Quotient.out_eq b))
  rw [QuotientGroup.eq]
  exact he

private def eval (x : X D) (d : group h) : (forget h ⁻¹' {forget h x}) :=
  ⟨d.val x, d.property x⟩

private theorem eval_injective (hcov : IsCoveringMap (forget h)) (x : X D) :
    Function.Injective (eval h x) := by
  intro a b hab
  apply Subtype.ext
  apply Diffeomorph.ext
  have he : forget h ∘ a.val = forget h ∘ b.val :=
    funext fun y => (a.property y).trans (b.property y).symm
  have heq := hcov.eq_of_comp_eq a.val.continuous b.val.continuous he x (congrArg Subtype.val hab)
  exact fun y => congrFun heq y

/-- A nonidentity deck transformation has no fixed points. -/
theorem free (hcov : IsCoveringMap (forget h)) {d : Analytic.Aut (gammaDelta N D)}
    (hd : d ∈ group h) (hne : d ≠ 1) (x : X D) : d x ≠ x := by
  intro hx
  have he : (⟨d, hd⟩ : group h) = 1 := eval_injective h hcov x (Subtype.ext hx)
  exact hne (congrArg Subtype.val he)

private theorem card_fibre (hcov : IsCoveringMap (forget h)) (x : X D) :
    Nat.card (forget h ⁻¹' {forget h x}) = degree (forget h) := by
  let := compact D
  let f := forget h
  have hram := f.isCoveringMap_iff_ramificationDegree_eq_zero.mp hcov
  have hbranches := f.branchValues_eq_empty_iff.mpr hram
  have hx : f x ∉ f.branchValues := by rw [hbranches]; exact Set.notMem_empty _
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (f.finite_fiber (f x))]
  exact (f.card_fiber_eq_degree_iff (f x)).mpr hx

/-- The projective diamond classes inject into the deck group, which in turn
injects into any fibre by uniqueness of lifts. Both outer sets have size the
degree of the map. -/
theorem card_group (hcov : IsCoveringMap (forget h)) :
    Nat.card (group h) = degree (forget h) := by
  obtain ⟨x, _, _⟩ := (forget h).nonconstant
  let := ((forget h).finite_fiber (forget h x)).to_subtype
  let := Finite.of_injective (eval h x) (eval_injective h hcov x)
  exact le_antisymm
    ((Nat.card_le_card_of_injective _ (eval_injective h hcov x)).trans_eq (card_fibre h hcov x))
    ((card_classes h).symm.trans_le (Nat.card_le_card_of_injective _ (ofClass_injective h)))

/-- The fibres of the forgetful map are exactly the deck orbits. -/
theorem fibre (hcov : IsCoveringMap (forget h)) (x y : X D) :
    forget h y = forget h x ↔ ∃ d ∈ group h, d x = y := by
  let := ((forget h).finite_fiber (forget h x)).to_subtype
  have he := (Nat.bijective_iff_injective_and_card (eval h x)).mpr
    ⟨eval_injective h hcov x, (card_group h hcov).trans (card_fibre h hcov x).symm⟩
  constructor
  · intro hy
    obtain ⟨d, hd⟩ := he.surjective ⟨y, hy⟩
    exact ⟨d, d.property, congrArg Subtype.val hd⟩
  · rintro ⟨d, hd, rfl⟩
    exact hd x

/-- Every deck transformation comes from a projective diamond. -/
theorem exists_deck (hcov : IsCoveringMap (forget h)) {d : Analytic.Aut (gammaDelta N D)}
    (hd : d ∈ group h) : ∃ g : Γ E, deck D g = d := by
  let := compact D
  let := Nat.finite_of_card_ne_zero ((card_group h hcov).symm ▸ (degree_pos (forget h)).ne')
  have he := (Nat.bijective_iff_injective_and_card (ofClass h)).mpr
    ⟨ofClass_injective h, (card_classes h).trans (card_group h hcov).symm⟩
  obtain ⟨q, hq⟩ := he.surjective ⟨d, hd⟩
  exact ⟨q.out, congrArg Subtype.val hq⟩

theorem modular (hcov : IsCoveringMap (forget h)) {d : Analytic.Aut (gammaDelta N D)}
    (hd : d ∈ group h) : Analytic.IsModular d := by
  obtain ⟨g, rfl⟩ := exists_deck h hcov hd
  exact normalizerAut_isModular _

end Paper60.SectionEight.DiamondDeck
