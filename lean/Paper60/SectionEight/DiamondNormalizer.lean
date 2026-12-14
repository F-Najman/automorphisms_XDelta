import Paper60.SectionEight.DiamondDeck
import TauCeti.Analysis.Complex.RiemannSurface.Descent

/-! # The normalizer of the diamonds of an unramified cover

The automorphisms preserving the fibres as a partition form the normalizer
of the deck group. Descent to the base gives a homomorphism on this
normalizer, with kernel exactly the deck group.
-/

noncomputable section

namespace Paper60.SectionEight.DiamondDeck

open TauCeti TauCeti.RiemannSurface
open Analytic ClaudeWork.DescentModular Yang37.Descent

attribute [local instance] compact

variable {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)

abbrev norm := Subgroup.normalizer (group h : Set (Aut (gammaDelta N D)))

theorem mem_norm_of_descends (u : Aut (gammaDelta N D)) (v : Aut (gammaDelta N E))
    (hv : ∀ x, forget h (u x) = v (forget h x)) : u ∈ norm h := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro d
  constructor
  · intro hd x
    change forget h (u (d (u.symm x))) = forget h x
    rw [hv, show forget h (d (u.symm x)) = forget h (u.symm x) from hd _, ← hv,
      u.apply_symm_apply]
  · intro hd x
    have he := hd (u x)
    change forget h (u (d (u.symm (u x)))) = forget h (u x) at he
    rw [u.symm_apply_apply, hv, hv] at he
    exact v.injective he

variable (hcov : IsCoveringMap (forget h))

include hcov in
private theorem preserve (u : Aut (gammaDelta N D)) (hu : u ∈ norm h)
    {x y : X D} (he : forget h x = forget h y) : forget h (u x) = forget h (u y) := by
  obtain ⟨d,hd,rfl⟩ := (fibre h hcov y x).mp he
  have hd' : u * d * u⁻¹ ∈ group h := ((Subgroup.mem_normalizer_iff.mp hu) d).mp hd
  have he' := hd' (u y)
  change forget h (u (d (u.symm (u y)))) = forget h (u y) at he'
  rwa [u.symm_apply_apply] at he'

include hcov in
theorem descends_of_mem_norm (u : Aut (gammaDelta N D)) (hu : u ∈ norm h) :
    ∃ v : Aut (gammaDelta N E), ∀ x, forget h (u x) = v (forget h x) := by
  let f := forget h
  have hnc : ∃ x y, (f ∘ u) x ≠ (f ∘ u) y := by
    obtain ⟨x, y, hxy⟩ := f.nonconstant
    exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
  let fu := FiniteHolomorphicMap.ofMDifferentiable
    (f.holomorphic.comp (u.mdifferentiable (by simp))) hnc
  have hcompat (x y : X D) : f x = f y ↔ fu x = fu y := by
    change forget h x = forget h y ↔ forget h (u x) = forget h (u y)
    refine ⟨preserve h hcov u hu, fun he ↦ ?_⟩
    have hh := preserve h hcov u⁻¹ ((norm h).inv_mem hu) he
    simpa only [Diffeomorph.inv_apply, u.symm_apply_apply] using hh
  obtain ⟨v,hv,_⟩ := f.existsUnique_biholomorph_comp_eq fu hcompat
  exact ⟨v,fun x ↦ (congrFun hv x).symm⟩

private theorem eq_on_base {v w : Aut (gammaDelta N E)}
    (he : ∀ x, v (forget h x) = w (forget h x)) : v = w := by
  apply Diffeomorph.ext
  intro y
  obtain ⟨x,rfl⟩ := forget_surjective h y
  exact he x

/-- The descent homomorphism on the normalizer of the full deck group. -/
def descent : norm h →* Aut (gammaDelta N E) where
  toFun u := (descends_of_mem_norm h hcov u u.property).choose
  map_one' := eq_on_base h fun x ↦
    ((descends_of_mem_norm h hcov _ (1 : norm h).property).choose_spec x).symm
  map_mul' u v := by
    apply eq_on_base h
    intro x
    rw [← (descends_of_mem_norm h hcov _ (u * v).property).choose_spec,
      Diffeomorph.mul_apply, ← (descends_of_mem_norm h hcov _ v.property).choose_spec,
      ← (descends_of_mem_norm h hcov _ u.property).choose_spec]
    rfl

theorem descent_apply (u : norm h) (x : X D) :
    forget h (u.val x) = descent h hcov u (forget h x) :=
  (descends_of_mem_norm h hcov _ u.property).choose_spec x

theorem descent_ker :
    (descent h hcov).ker = (group h).subgroupOf (norm h) := by
  ext u
  rw [MonoidHom.mem_ker]
  constructor
  · intro hu x
    change forget h (u.val x) = forget h x
    rw [descent_apply h hcov u, hu]
    rfl
  · intro hu
    apply eq_on_base h
    intro x
    rw [← descent_apply]
    exact hu x

theorem card_norm :
    Nat.card (norm h) = degree (forget h) * Nat.card (descent h hcov).range := by
  rw [← Subgroup.card_ker_mul_card_range (descent h hcov), descent_ker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show group h ≤ norm h from
      Subgroup.le_normalizer)).toEquiv, card_group h hcov]

theorem modular_iff (hs : (-1 : (ZMod N)ˣ) ∈ D) (u : norm h) :
    IsModular u.val ↔ IsModular (descent h hcov u) :=
  isModular_iff_of_descends hs h _ _ (descent_apply h hcov u)

end Paper60.SectionEight.DiamondDeck
