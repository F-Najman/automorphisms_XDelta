import CheckAnalyticPicard
import CheckDiamondCoefficientExtension
import CheckLevelGroup

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve Paper60.OggHecke
open Subgroup.CompactifiedQuotient TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  Paper60.GonalityBridge
open scoped MatrixGroups Manifold UpperHalfPlane

noncomputable section

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "ΓΔ" => gammaDelta N Δ
local notation "GΔ" => Analytic.projectiveGroup ΓΔ
local notation "XΔ" => Subgroup.CompactifiedQuotient GΔ
local notation "F₀" => xHFunctionField N Δ

local instance : CompactSpace XΔ :=
  (ΓΔ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The compact analytic diamond induced by an integral Gamma0 matrix. -/
def analyticDiamond (γ : Gamma0 N) : Analytic.Aut ΓΔ := by
  apply Analytic.normalizerAut
  refine ⟨sl2zToPSL2R γ, ?_⟩
  have hn : ((ΓΔ).subgroupOf (Gamma0 N)).Normal := by
    rw [← gammaH_eq_gammaDelta]
    exact CohCarrier.GammaH_normal_in_Gamma0 N Δ
  have hl := (Subgroup.normal_subgroupOf_iff_le_normalizer (gammaDelta_le_gamma0 N Δ)).mp hn
  exact Subgroup.le_normalizer_map sl2zToPSL2R
    (Subgroup.mem_map_of_mem sl2zToPSL2R (hl γ.property))

omit [NeZero N] in
theorem analyticDiamond_ofQuotient (γ : Gamma0 N) (z : ℍ) :
    analyticDiamond N Δ γ (ofQuotient (Quotient.mk'' z)) =
      ofQuotient (Quotient.mk'' ((γ : SL(2, ℤ)) • z)) := by
  change ofQuotient (Quotient.mk'' (sl2zToPSL2R γ • z)) = _
  rw [UpperHalfPlane.sl2zToPSL2R_smul]

omit [NeZero N] in
theorem analyticDiamond_symm_ofQuotient (γ : Gamma0 N) (z : ℍ) :
    (analyticDiamond N Δ γ).symm (ofQuotient (Quotient.mk'' z)) =
      ofQuotient (Quotient.mk'' (((γ : SL(2, ℤ))⁻¹) • z)) := by
  apply (analyticDiamond N Δ γ).injective
  change analyticDiamond N Δ γ ((analyticDiamond N Δ γ).symm (ofQuotient (Quotient.mk'' z))) =
    analyticDiamond N Δ γ (ofQuotient (Quotient.mk'' ((γ : SL(2, ℤ))⁻¹ • z)))
  rw [Diffeomorph.apply_symm_apply, analyticDiamond_ofQuotient, smul_inv_smul]

set_option maxHeartbeats 1500000 in
private theorem analyticBiholomorphPicZero_mk_diamond (u : Analytic.Aut ΓΔ)
    (E : WeilDivisor XΔ) (hE : WeilDivisor.degree E = 0) :
    analyticBiholomorphPicZero u (analyticPicZeroMk E hE) =
      analyticPicZeroMk (WeilDivisor.pushforward u E)
        (by rwa [WeilDivisor.degree_pushforward]) := by
  apply Subtype.ext
  unfold analyticBiholomorphPicZero analyticPicZeroPushforward
  let f : FiniteHolomorphicMap XΔ XΔ :=
    FiniteHolomorphicMap.ofMDifferentiable (u.mdifferentiable (by simp)) (by
      obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := XΔ)
      obtain ⟨x, y, hxy⟩ := β.nonconstant
      exact ⟨x, y, fun h => hxy (congrArg β (u.injective h))⟩)
  let S := MeromorphicFunction.orderSystem XΔ
  let T := S.divisorClass.comp (WeilDivisor.pushforward f)
  change _ = T E
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass S T
    (fun u => S.divisorClass_eq_zero_iff.mpr (pushforward_principal f u)) E

private theorem analyticAut_picard
    (x₀ : XΔ) (r : Analytic.Aut ΓΔ)
    (σ : laurentBaseChange ℂ F₀ ≃ₐ[ℂ] laurentBaseChange ℂ F₀)
    (hσ : ∀ z : ℍ, analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
        (r (ofQuotient (Quotient.mk'' z))) =
      σ • analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (ofQuotient (Quotient.mk'' z))) :
    (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom.comp
        (analyticBiholomorphPicZero r) =
      (DistribSMul.toAddMonoidHom (Pic0 ℂ (laurentBaseChange ℂ F₀)) σ).comp
        (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom := by
  classical
  let f := analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
  let c := (Set.finite_range (ofCusp (Γ := GΔ))).toFinset
  apply analyticPicZero_hom_ext_off_finite c
  intro E hE hc
  have hpoint (x) (hx : x ∈ E.support) : f (r x) = σ • f x := by
    cases x with
    | ofCusp C =>
      exact ((Finset.disjoint_left.mp hc) hx ((Set.Finite.mem_toFinset _).mpr ⟨C, rfl⟩)).elim
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h z => exact hσ z
  have hdiv : WeilDivisor.pushforward f (WeilDivisor.pushforward r E) =
      σ • (WeilDivisor.pushforward f E : Divisor ℂ (laurentBaseChange ℂ F₀)) := by
    let L := (WeilDivisor.pushforward f).comp (WeilDivisor.pushforward r)
    let R := (DistribSMul.toAddMonoidHom (Divisor ℂ (laurentBaseChange ℂ F₀)) σ).comp
      (WeilDivisor.pushforward f)
    change L E = R E
    have hre : E = ∑ x ∈ E.support, Finsupp.single x (E x) := (Finsupp.sum_single E).symm
    conv_lhs => rw [hre]
    conv_rhs => rw [hre]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    change WeilDivisor.pushforward f (WeilDivisor.pushforward r (Finsupp.single x (E x))) =
      σ • (WeilDivisor.pushforward f (Finsupp.single x (E x)) : Divisor ℂ (laurentBaseChange ℂ F₀))
    simp only [WeilDivisor.pushforward, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      Divisor.smul_single]
    rw [hpoint x hx]
  change analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
      (analyticBiholomorphPicZero r (analyticPicZeroMk E hE)) =
    σ • analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ (analyticPicZeroMk E hE)
  rw [analyticBiholomorphPicZero_mk_diamond N Δ, analyticToNativePic0Equiv_mk, analyticToNativePic0Equiv_mk,
    Pic0.smul_mk]
  exact congrArg Pic0.mk (Subtype.ext hdiv)

/-- The arithmetic diamond with lower-right label d extends to the same complex automorphism
that acts on the compact analytic Picard group. The same coefficient extension identifies the
direct and inverse actions. -/
theorem analyticDiamond_matches_arithmetic (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (γ : Gamma0 N) (d : (ZMod N)ˣ) (hd : gamma0UnitMap N γ = d) (x₀ : XΔ) :
    ∃ σ : laurentBaseChange ℂ F₀ ≃ₐ[ℂ] laurentBaseChange ℂ F₀,
      (∀ x : xHFunctionFieldBar N Δ,
        complexFourierEmbedding ι F₀ (diamondAutHBar N Δ d x) =
          σ (complexFourierEmbedding ι F₀ x)) ∧
      (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom.comp
          (analyticBiholomorphPicZero (analyticDiamond N Δ γ)) =
        (DistribSMul.toAddMonoidHom (Pic0 ℂ (laurentBaseChange ℂ F₀)) σ).comp
          (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom ∧
      (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom.comp
          (analyticBiholomorphPicZero (analyticDiamond N Δ γ).symm) =
        (DistribSMul.toAddMonoidHom (Pic0 ℂ (laurentBaseChange ℂ F₀)) σ⁻¹).comp
          (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).toAddMonoidHom := by
  have hγ : (((((γ⁻¹ : Gamma0 N) : SL(2, ℤ)) 0 0) : ℤ) : ZMod N) = (d : ZMod N) := by
    rw [upperLeft_eq_inv_lowerRight, map_inv, inv_inv, hd]
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf (CohCarrier.GammaH N Δ)
    (translation_mem_gammaH N Δ) F₀ rfl
  obtain ⟨σ, hσ, hp⟩ := exists_complexDiamond ι N Δ d γ⁻¹ hγ D
  have hp' (z : ℍ) : σ • D.pt z = D.pt ((γ : SL(2, ℤ)) • z) := by
    change SemilinearAut.ofAlgAut σ • D.pt z = D.pt ((γ : SL(2, ℤ)) • z)
    rw [hp]
    simp
  refine ⟨σ, hσ, analyticAut_picard N Δ x₀ (analyticDiamond N Δ γ) σ ?_,
    analyticAut_picard N Δ x₀ (analyticDiamond N Δ γ).symm σ⁻¹ ?_⟩
  · intro z
    rw [analyticDiamond_ofQuotient, analyticFourierPlace_eq N Δ D,
      analyticFourierPlace_eq N Δ D, hp']
  · intro z
    rw [analyticDiamond_symm_ofQuotient, analyticFourierPlace_eq N Δ D, analyticFourierPlace_eq N Δ D]
    apply (MulAction.injective σ)
    change σ • D.pt ((γ : SL(2, ℤ))⁻¹ • z) = σ • (σ⁻¹ • D.pt z)
    rw [smul_inv_smul, hp', smul_inv_smul]

#print axioms analyticDiamond_ofQuotient
#print axioms analyticDiamond_symm_ofQuotient
#print axioms analyticDiamond_matches_arithmetic

end
end Paper60.OggPort
