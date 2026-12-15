import CheckFourierForgetCommutes

/-! # Detecting lifts on the arithmetic Fourier field

Arithmetic functions generate the complex function field after adjoining the
constants. Equality of the two arithmetic pullbacks therefore detects equality
of the analytic maps. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke TauCeti.RiemannSurface
open MeromorphicFunction Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[ℚbar] Fa n d)
local notation "X" n:max d:max => Analytic.Curve (gammaDelta n d)
local notation "pt" H:max z:max => ofQuotient (Γ := Analytic.projectiveGroup H) (Quotient.mk'' z)

variable (N : ℕ) [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ} (ι : ℚbar →ₐ[ℚ] ℂ)

private theorem algHom_ext_of_adjoin {F L : Type*} [Field F] [Field L] [Algebra ℂ F] [Algebra ℂ L]
    {s : Set F} (h : IntermediateField.adjoin ℂ s = ⊤)
    {φ ψ : F →ₐ[ℂ] L} (he : ∀ x ∈ s, φ x = ψ x) : φ = ψ := by
  let E := IntermediateField.adjoin ℂ s
  have heq : φ.comp E.val = ψ.comp E.val :=
    IntermediateField.adjoin_algHom_ext ℂ (fun x hx ↦ he x hx)
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun heq (⟨x, by change x ∈ IntermediateField.adjoin ℂ s; rw [h]; trivial⟩ : E)

/-- Equality of pullbacks can be checked on the arithmetic Fourier functions. -/
theorem fourierMeromorphic_ext {L : Type*} [Field L] [Algebra ℂ L]
    {φ ψ : MeromorphicFunction (X N Δ) →ₐ[ℂ] L}
    (h : ∀ f : Fa N Δ, φ (fourierMeromorphic N Δ ι f) = ψ (fourierMeromorphic N Δ ι f)) :
    φ = ψ := by
  let K := xHFunctionField N Δ
  let e := analyticFourierEquiv N Δ
  have he : φ.comp e.symm.toAlgHom = ψ.comp e.symm.toAlgHom := by
    apply algHom_ext_of_adjoin (adjoin_range_complexFourierEmbedding ι K)
    rintro _ ⟨x, rfl⟩
    exact h x
  apply AlgHom.ext
  intro f
  have eq := DFunLike.congr_fun he (e f)
  change φ (e.symm (e f)) = ψ (e.symm (e f)) at eq
  rwa [e.symm_apply_apply] at eq

/-- A geometric lift along the field inclusion is equivalent to an analytic
lift along the given forgetful map. -/
theorem fourierForget_commutes_iff (h : Δ ≤ Δ') {Γ : Subgroup SL(2, ℤ)}
    (hΓ : gammaDelta N Δ' = Γ)
    (π : FiniteHolomorphicMap (X N Δ) (Analytic.Curve Γ))
    (hπ : ∀ z : ℍ, π (pt (gammaDelta N Δ) z) = pt Γ z)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (hg' : 2 ≤ Analytic.genus (gammaDelta N Δ'))
    (a : Ga N Δ) (b : Ga N Δ') :
    (∀ x, π (fourierAutEquiv N Δ ι hg a x) = fourierAutEquivOfEq N ι hg' hΓ b (π x)) ↔
      ∀ f : Fa N Δ', a (fourierForget N h f) = fourierForget N h (b f) := by
  refine ⟨fourierForget_commutes N ι h hΓ π hπ hg hg' a b, ?_⟩
  subst Γ
  intro ha x
  let u := fourierAutEquiv N Δ ι hg a
  let v := fourierAutEquiv N Δ' ι hg' b
  let P := comapₐ π π.holomorphic π.nonconstant
  have hi (f : Fa N Δ') : a⁻¹ (fourierForget N h f) = fourierForget N h (b⁻¹ f) := by
    apply a.symm_apply_eq.mpr
    rw [ha, show b (b⁻¹ f) = f from b.apply_symm_apply f]
  have he : (comapAlgEquiv u).toAlgHom.comp P = P.comp (comapAlgEquiv v).toAlgHom := by
    apply fourierMeromorphic_ext N ι
    intro f
    change comapAlgEquiv u (P (fourierMeromorphic N Δ' ι f)) =
      P (comapAlgEquiv v (fourierMeromorphic N Δ' ι f))
    dsimp only [u, v, P]
    rw [← fourierMeromorphic_forget N ι h π hπ, ← fourierMeromorphic_inv,
      ← fourierMeromorphic_inv, hi, fourierMeromorphic_forget N ι h π hπ]
  have : CompactSpace (X N Δ') :=
    (gammaDelta N Δ').isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  by_contra hn
  obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne hn
  exact hf (congrArg (fun t : MeromorphicFunction (X N Δ) ↦ t x) (DFunLike.congr_fun he f))

/-- The arithmetic lift relation for the exceptional level-63 cover
characterizes the analytic one. -/
theorem fourierForget63_commutes_iff
    (hg : 2 ≤ Analytic.genus (gammaDelta 63 delta63)) (hg' : 2 ≤ Analytic.genus (gammaDelta 63 ⊤))
    (a : Ga 63 delta63) (b : Ga 63 ⊤) :
    (∀ x, level63Forgetful (fourierAutEquiv 63 delta63 ι hg a x) =
      fourierAutEquivTop 63 ι hg' b (level63Forgetful x)) ↔
    ∀ f : Fa 63 ⊤, a (fourierForget 63 (Δ := delta63) le_top f) = fourierForget 63 le_top (b f) :=
  fourierForget_commutes_iff 63 ι le_top (gammaDelta_top_eq 63) level63Forgetful
    (fun _ ↦ rfl) hg hg' a b

#print axioms fourierMeromorphic_ext
#print axioms fourierForget_commutes_iff
#print axioms fourierForget63_commutes_iff

end Paper60.OggPort
