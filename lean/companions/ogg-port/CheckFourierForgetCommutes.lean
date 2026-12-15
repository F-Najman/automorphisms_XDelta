import CheckFourierForget

/-! # Naturality of the geometric comparison for forgetful maps

A map induced by the identity on the upper half-plane preserves Laurent
expansions at the width-one cusp. Consequently the inverse-pullback
comparison intertwines lifts along the map with lifts along the arithmetic
inclusion. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke TauCeti.RiemannSurface
open MeromorphicFunction Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[ℚbar] Fa n d)
local notation "X" n:max d:max => Analytic.Curve (gammaDelta n d)

section Realization

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ι : ℚbar →ₐ[ℚ] ℂ)

/-- Realization of arithmetic Fourier functions on the compact Riemann surface. -/
def fourierMeromorphic : Fa N Δ →+* MeromorphicFunction (X N Δ) :=
  (analyticFourierEquiv N Δ).symm.toRingEquiv.toRingHom.comp
    (complexFourierEmbedding ι (xHFunctionField N Δ))

theorem fourierMeromorphic_qExpansion (f : Fa N Δ) :
    analyticQExpansion N Δ (fourierMeromorphic N Δ ι f) =
      coeffMap ι.toRingHom (f : LaurentSeries ℚbar) := by
  exact congrArg (fun x : laurentBaseChange ℂ (xHFunctionField N Δ) ↦ (x : LaurentSeries ℂ))
    ((analyticFourierEquiv N Δ).apply_symm_apply (complexFourierEmbedding ι _ f))

theorem fourierMeromorphic_inv (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (a : Ga N Δ) (f : Fa N Δ) :
    fourierMeromorphic N Δ ι (a⁻¹ f) =
      comapAlgEquiv (fourierAutEquiv N Δ ι hg a) (fourierMeromorphic N Δ ι f) :=
  (analyticFourierEquiv N Δ).symm_apply_eq.mpr (fourierAutEquiv_descends N Δ ι hg a f)

end Realization

variable (N : ℕ) [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ} (ι : ℚbar →ₐ[ℚ] ℂ)

local notation "pt" H:max z:max => ofQuotient (Γ := Analytic.projectiveGroup H) (Quotient.mk'' z)

/-- The map on the complex curve pulls back arithmetic functions exactly by
the natural inclusion. -/
theorem fourierMeromorphic_forget (h : Δ ≤ Δ')
    (π : FiniteHolomorphicMap (X N Δ) (X N Δ'))
    (hπ : ∀ z : ℍ, π (pt (gammaDelta N Δ) z) = pt (gammaDelta N Δ') z)
    (f : Fa N Δ') :
    fourierMeromorphic N Δ ι (fourierForget N h f) =
      comapₐ π π.holomorphic π.nonconstant (fourierMeromorphic N Δ' ι f) := by
  apply (show Function.Injective (analyticQExpansion N Δ) from (analyticQExpansion N Δ).injective)
  rw [fourierMeromorphic_qExpansion, fourierForget_coe,
    ← fourierMeromorphic_qExpansion N Δ' ι f, analyticQExpansion_apply, analyticQExpansion_apply]
  congr 1
  funext z
  exact congrArg (fourierMeromorphic N Δ' ι f).finitePart (hπ z).symm

/-- Compatibility for any two nested subgroups, allowing an equivalent
presentation of the target as an SL₂ subgroup. -/
theorem fourierForget_commutes (h : Δ ≤ Δ') {Γ : Subgroup SL(2, ℤ)}
    (hΓ : gammaDelta N Δ' = Γ)
    (π : FiniteHolomorphicMap (X N Δ) (Analytic.Curve Γ))
    (hπ : ∀ z : ℍ, π (pt (gammaDelta N Δ) z) = pt Γ z)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (hg' : 2 ≤ Analytic.genus (gammaDelta N Δ'))
    (a : Ga N Δ) (b : Ga N Δ')
    (hlift : ∀ x, π (fourierAutEquiv N Δ ι hg a x) = fourierAutEquivOfEq N ι hg' hΓ b (π x))
    (f : Fa N Δ') :
    a (fourierForget N h f) = fourierForget N h (b f) := by
  subst Γ
  have he (y : Fa N Δ') :
      a⁻¹ (fourierForget N h y) = fourierForget N h (b⁻¹ y) := by
    apply (fourierMeromorphic N Δ ι).injective
    rw [fourierMeromorphic_inv N Δ ι hg, fourierMeromorphic_forget N ι h π hπ,
      fourierMeromorphic_forget N ι h π hπ, fourierMeromorphic_inv N Δ' ι hg']
    apply MeromorphicFunction.ext
    intro x
    exact congrArg (fourierMeromorphic N Δ' ι y) (hlift x)
  have he' := he (b f)
  rw [show b⁻¹ (b f) = f from b.symm_apply_apply f] at he'
  exact (a.symm_apply_eq.mp he').symm

/-- The arithmetic and analytic lifts at the unramified double cover of level 63. -/
theorem fourierForget63_commutes
    (hg : 2 ≤ Analytic.genus (gammaDelta 63 delta63)) (hg' : 2 ≤ Analytic.genus (gammaDelta 63 ⊤))
    (a : Ga 63 delta63) (b : Ga 63 ⊤)
    (hlift : ∀ x, level63Forgetful (fourierAutEquiv 63 delta63 ι hg a x) =
      fourierAutEquivTop 63 ι hg' b (level63Forgetful x))
    (f : Fa 63 ⊤) :
    a (fourierForget 63 (Δ := delta63) le_top f) = fourierForget 63 le_top (b f) :=
  fourierForget_commutes 63 ι le_top (gammaDelta_top_eq 63) level63Forgetful
    (fun _ ↦ rfl) hg hg' a b hlift f

#print axioms fourierMeromorphic
#print axioms fourierMeromorphic_qExpansion
#print axioms fourierMeromorphic_inv
#print axioms fourierMeromorphic_forget
#print axioms fourierForget_commutes
#print axioms fourierForget63_commutes

end
end Paper60.OggPort
