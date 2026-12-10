import Paper60.Exceptional37Work.Fields
import Paper60.Exceptional37Work.NormCube
import Paper60.Gamma0ThirtySevenInvolution

/-! Lifting the hyperelliptic involution of `X₀(37)` along the cyclic triple cover. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold IntermediateField MatrixGroups

section FieldLevel

variable {K L : Type*} [Field K] [Algebra ℂ K] [Field L] [Algebra ℂ L] [Algebra K L]
  [IsScalarTower ℂ K L]

/-- A genus-two function field has a hyperelliptic involution fixing six places, which lifts to
every cubic Kummer extension whose radicand has divisor divisible by three. -/
theorem field_lift (hF : IsFunctionField ℂ K) (hex : IsIntegrallyClosedIn ℂ K)
    (hg : genus ℂ K = 2) (kd : Kummer K L)
    (hcube : ∀ P : Place ℂ K, ∃ n : ℤ, P.ord kd.h = 3 * n) :
    ∃ σ : K ≃ₐ[ℂ] K, σ ≠ 1 ∧ (∃ S : Finset (Place ℂ K), S.card = 6 ∧ ∀ Q ∈ S, Q.map σ = Q) ∧
      ∃ τ : L ≃ₐ[ℂ] L, ∀ k, τ (algebraMap K L k) = algebraMap K L (σ k) := by
  have hhyp := isHyperellipticFunctionField_of_genus_eq_two hF hex (two_ne_zero) hg
  obtain ⟨x, hx, hdeg, hsep⟩ := hhyp.exists_separable_finrank_adjoin_eq_two
  have : FiniteDimensional ℂ⟮x⟯ K := Module.finite_of_finrank_pos (by omega)
  have hcard := IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two ℂ⟮x⟯ hdeg
  have hfin : Finite (ℂ⟮x⟯.fixingSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hnt : Nontrivial (ℂ⟮x⟯.fixingSubgroup) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨⟨σ, hσ⟩, hne⟩ := exists_ne (1 : ℂ⟮x⟯.fixingSubgroup)
  have hσ' : ∀ y : ℂ⟮x⟯, σ y = y :=
    fun y => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ y y.2
  let τ0 : K ≃ₐ[ℂ⟮x⟯] K := { σ with commutes' := fun y => hσ' y }
  have hσ1 : σ ≠ 1 := fun h => hne (Subtype.ext h)
  obtain ⟨u, hu⟩ := norm_mul_cube hF x hx hdeg σ hσ1 hσ' kd.h kd.h_ne hcube
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [kd.finrank_eq]; norm_num)
  obtain ⟨τ, hτ⟩ := kd.exists_lift σ.toRingEquiv u hu
  refine ⟨σ, hσ1, ⟨(Divisor.different ℂ K hx.isFunctionField_adjoin).support, ?_, ?_⟩, ?_⟩
  · rw [card_support_different_adjoin hx hdeg, hg]
  · intro Q hQ
    symm
    exact eq_of_restrict_eq_of_mem_support_different hx hdeg hQ
      (Place.restrict_map_restrictScalars Q τ0).symm
  · refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun c => ?_, hτ⟩
    have e : algebraMap ℂ L c = algebraMap K L (algebraMap ℂ K c) :=
      IsScalarTower.algebraMap_apply ℂ K L c
    rw [e, hτ]
    show algebraMap K L (σ (algebraMap ℂ K c)) = _
    rw [σ.commutes]

end FieldLevel

section Curve

theorem field_genus : TauCeti.genus ℂ BaseField = 2 := field37_genus

/-- **The lifted hyperelliptic involution.** There is a biholomorphism `ι` of `X₀(37)`, not the
identity, fixing six points, and a biholomorphism of `X_Δ₃₇(37)` lying over it. -/
theorem exists_lift_curve :
    ∃ (ι : Analytic.Aut G) (u : Analytic.Aut H), ι ≠ Diffeomorph.refl _ _ _ ∧
      (∃ S : Finset BaseCurve, S.card = 6 ∧ ∀ x ∈ S, ι x = x) ∧
      ∀ x : CoverCurve, forgetful (u x) = ι (forgetful x) := by
  classical
  obtain ⟨kd⟩ := nonempty_kummer
  obtain ⟨σ, hσ1, ⟨S, hS, hfix⟩, τ, hτ⟩ := field_lift
    (MeromorphicFunction.isFunctionField (X := BaseCurve)) isIntegrallyClosedIn_of_isAlgClosed
    field_genus kd (cube_ord kd)
  refine ⟨MeromorphicComparison.comapEquiv.symm σ, MeromorphicComparison.comapEquiv.symm τ,
    ?_, ⟨S.image placeEquiv.symm, ?_, ?_⟩, ?_⟩
  · intro h
    apply hσ1
    have := congrArg (MeromorphicComparison.comapEquiv (X := BaseCurve) (Y := BaseCurve)) h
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
  · intro x
    by_contra hn
    obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne hn
    apply hf
    have h1 : comapAlgEquiv (MeromorphicComparison.comapEquiv.symm τ : Analytic.Aut H) =
        τ := MeromorphicComparison.comapEquiv.apply_symm_apply τ
    have h2 : comapAlgEquiv (MeromorphicComparison.comapEquiv.symm σ : Analytic.Aut G) =
        σ := MeromorphicComparison.comapEquiv.apply_symm_apply σ
    have h3 := hτ f
    rw [← h1] at h3
    rw [← h2] at h3
    exact congrArg (fun t : CoverField => t x) h3

end Curve

#print axioms field_lift
#print axioms exists_lift_curve

end Level37
end Paper60
