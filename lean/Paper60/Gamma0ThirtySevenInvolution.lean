import Paper60.Gamma0ThirtySeven
import Paper60.Level63FiniteAutomorphisms
import Paper60.Level63LiftComparison
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.BranchPlaces
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Automorphism

/-! The hyperelliptic involution of a complex function field of genus two. -/

namespace Paper60

open TauCeti
open scoped IntermediateField

section FieldLevel

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- Over `ℂ`, a function field of genus two has a nontrivial automorphism fixing at least four
places of degree one. -/
theorem exists_involution_fixing_places (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hg : genus ℂ F = 2) :
    ∃ σ : F ≃ₐ[ℂ] F, σ ≠ 1 ∧ ∃ S : Finset (Place ℂ F), S.card = 6 ∧ ∀ Q ∈ S, Q.map σ = Q := by
  have hhyp := isHyperellipticFunctionField_of_genus_eq_two hF hex (two_ne_zero) hg
  obtain ⟨x, hx, hdeg, hsep⟩ := hhyp.exists_separable_finrank_adjoin_eq_two
  have : FiniteDimensional ℂ⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have hcard := IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two ℂ⟮x⟯ hdeg
  have hfin : Finite (ℂ⟮x⟯.fixingSubgroup) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hnt : Nontrivial (ℂ⟮x⟯.fixingSubgroup) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨⟨σ, hσ⟩, hne⟩ := exists_ne (1 : ℂ⟮x⟯.fixingSubgroup)
  have hσ' : ∀ y : ℂ⟮x⟯, σ y = y := fun y => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ y y.2
  let τ : F ≃ₐ[ℂ⟮x⟯] F := { σ with commutes' := fun y => hσ' y }
  refine ⟨σ, fun h => hne (Subtype.ext h), (Divisor.different ℂ F hx.isFunctionField_adjoin).support,
    ?_, fun Q hQ => ?_⟩
  · rw [card_support_different_adjoin hx hdeg, hg]
  · symm
    exact eq_of_restrict_eq_of_mem_support_different hx hdeg hQ
      (Place.restrict_map_restrictScalars Q τ).symm

end FieldLevel

section Curve

open TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

/-- The actual compact modular curve `X₀(37)`. -/
abbrev X37 := Analytic.Curve (gammaDelta 37 ⊤)

noncomputable local instance : CompactSpace X37 :=
  (gammaDelta 37 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable local instance : FiniteCWType X37 :=
  (gammaDelta 37 ⊤).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem field37_genus : TauCeti.genus ℂ (MeromorphicFunction X37) = 2 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X37)).trans gammaDelta37_genus)

/-- **The hyperelliptic involution of `X₀(37)`**: a biholomorphism, different from the identity,
that fixes six points of the curve. -/
theorem exists_involution_fixing_six_points :
    ∃ u : Analytic.Aut (gammaDelta 37 ⊤), u ≠ Diffeomorph.refl _ _ _ ∧
      ∃ S : Finset X37, S.card = 6 ∧ ∀ x ∈ S, u x = x := by
  obtain ⟨σ, hσ1, S, hS, hfix⟩ := exists_involution_fixing_places
    (MeromorphicFunction.isFunctionField (X := X37)) isIntegrallyClosedIn_of_isAlgClosed
    field37_genus
  classical
  refine ⟨MeromorphicComparison.comapEquiv.symm σ, ?_, S.image placeEquiv.symm, ?_, ?_⟩
  · intro h
    apply hσ1
    have := congrArg (MeromorphicComparison.comapEquiv (X := X37) (Y := X37)) h
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    apply AlgEquiv.ext
    intro f
    apply MeromorphicFunction.ext
    intro x
    rfl
  · rw [Finset.card_image_of_injective _ placeEquiv.symm.injective, hS]
  · intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    change MeromorphicComparison.points σ _ = _
    rw [MeromorphicComparison.points]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Place.mapEquiv_apply]
    have h1 : Q.map σ.symm = Q := by
      have := Place.map_symm_map σ Q
      rwa [hfix Q hQ] at this
    rw [h1]

end Curve

#print axioms exists_involution_fixing_places
#print axioms exists_involution_fixing_six_points

end Paper60
