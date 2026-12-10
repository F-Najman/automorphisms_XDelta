import CheckPicardCoefficientExtension
import Theorems.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.Thm_ModularCurve_ComplexPlaceDictionaryOf_ofAlgAut_smul_pt_eq_pt_inv_smul
import Theorems.Thm_ModularCurve_diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply
import Theorems.Thm_ModularCurve_exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero
import Theorems.Thm_ModularCurve_exists_algEquiv_laurentBaseChange_cover

set_option autoImplicit false

namespace Paper60.OggHecke

open AlgebraicCurve CongruenceSubgroup ModularCurve
open scoped MatrixGroups

local notation "ℚbar" => AlgebraicClosure ℚ

noncomputable section

variable (ι : ℚbar →ₐ[ℚ] ℂ)
variable (K : IntermediateField ℚ (LaurentSeries ℚ))

private def rationalSeries (L : Type*) [Field L] [Algebra ℚ L] (x : K) : laurentBaseChange L K :=
  ⟨coeffEmb L x, coeffEmb_mem_laurentBaseChange L x.2⟩

private theorem complexFourierEmbedding_rationalSeries (x : K) :
    complexFourierEmbedding ι K (rationalSeries K ℚbar x) = rationalSeries K ℂ x := by
  have hι : ι.toRingHom.comp (algebraMap ℚ ℚbar) = algebraMap ℚ ℂ := RingHom.ext ι.commutes
  apply Subtype.ext
  change coeffMap ι.toRingHom (coeffEmb ℚbar x) = coeffEmb ℂ x
  rw [coeffEmb, coeffMap_coeffMap, hι]
  rfl

private theorem complexFourierEmbedding_algebraMap (a : ℚbar) :
    complexFourierEmbedding ι K (algebraMap ℚbar (laurentBaseChange ℚbar K) a) =
      algebraMap ℂ (laurentBaseChange ℂ K) (ι a) := by
  apply Subtype.ext
  change coeffMap ι.toRingHom (algebraMap ℚbar (LaurentSeries ℚbar) a) =
    algebraMap ℂ (LaurentSeries ℂ) (ι a)
  rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
  rfl

private theorem complexFourierEmbedding_intertwines
    (σ : laurentBaseChange ℚbar K ≃ₐ[ℚbar] laurentBaseChange ℚbar K)
    (τ : laurentBaseChange ℂ K ≃ₐ[ℂ] laurentBaseChange ℂ K)
    (r : RingAut ↥K)
    (hσ : ∀ x : K, σ (rationalSeries K ℚbar x) = rationalSeries K ℚbar (r x))
    (hτ : ∀ x : K, τ (rationalSeries K ℂ x) = rationalSeries K ℂ (r x))
    (x : laurentBaseChange ℚbar K) :
    complexFourierEmbedding ι K (σ x) = τ (complexFourierEmbedding ι K x) := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  let : Algebra ℚbar ↥(laurentBaseChange ℂ K) :=
    ((algebraMap ℂ ↥(laurentBaseChange ℂ K)).comp ι.toRingHom).toAlgebra
  have : IsScalarTower ℚbar ℂ ↥(laurentBaseChange ℂ K) := .of_algebraMap_eq' rfl
  let E : laurentBaseChange ℚbar K →ₐ[ℚbar] laurentBaseChange ℂ K :=
    { complexFourierEmbedding ι K with commutes' := complexFourierEmbedding_algebraMap ι K }
  have he : E.comp σ.toAlgHom = (τ.restrictScalars ℚbar).toAlgHom.comp E := by
    refine IntermediateField.algHom_ext_of_eq_adjoin (F := ℚbar)
      (S := laurentBaseChange ℚbar K) (s := ⇑(coeffEmb ℚbar) '' (K : Set (LaurentSeries ℚ))) rfl ?_
    rintro _ ⟨a, ha, rfl⟩
    let y : K := ⟨a, ha⟩
    change complexFourierEmbedding ι K (σ (rationalSeries K ℚbar y)) =
      τ (complexFourierEmbedding ι K (rationalSeries K ℚbar y))
    rw [hσ, complexFourierEmbedding_rationalSeries, complexFourierEmbedding_rationalSeries, hτ]
  exact DFunLike.congr_fun he x

private def toRingAutHom {G F : Type*} [Group G] [Field F] {_ : Algebra ℚ F}
    (ρ : G →* (F ≃ₐ[ℚ] F)) : G →* RingAut F :=
  MonoidHom.mk' (fun g => (ρ g).toRingEquiv) (fun g h => by
    show (ρ (g * h)).toRingEquiv = _
    rw [map_mul]
    rfl)

private theorem toRingAutHom_eq_one {G F : Type*} [Group G] [Field F] {_ : Algebra ℚ F}
    (ρ : G →* (F ≃ₐ[ℚ] F)) (g : G) (h : ρ g = 1) : toRingAutHom ρ g = 1 := by
  show (ρ g).toRingEquiv = 1
  rw [h]
  rfl

/-- Extend FLT's diamond automorphism on the arithmetic Fourier field to complex coefficients.
The resulting action on interior places uses the inverse of the matrix defining pullback. -/
theorem exists_complexDiamond (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (γ : Gamma0 M)
    (hγ : (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod M) = (d : ZMod M))
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) :
    ∃ σC : laurentBaseChange ℂ (xHFunctionField M H) ≃ₐ[ℂ] laurentBaseChange ℂ (xHFunctionField M H),
      (∀ x : xHFunctionFieldBar M H,
        complexFourierEmbedding ι (xHFunctionField M H) (diamondAutHBar M H d x) =
          σC (complexFourierEmbedding ι (xHFunctionField M H) x)) ∧
      ∀ z : UpperHalfPlane,
        SemilinearAut.ofAlgAut σC • D.pt z = D.pt ((γ : SL(2, ℤ))⁻¹ • z) := by
  let F := xHFunctionField M H
  obtain ⟨ρ, hρΓ, _, _, hρslash⟩ :=
    ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero ℚ M H
  let ρr := toRingAutHom ρ
  have hρrΓ (g : Gamma0 M) (hg : (g : SL(2, ℤ)) ∈ CohCarrier.GammaH M H) : ρr g = 1 :=
    toRingAutHom_eq_one ρ g (hρΓ g hg)
  have hrat (x : F) : diamondAutHBar M H d (rationalSeries F ℚbar x) =
      rationalSeries F ℚbar (ρr γ x) :=
    Subtype.ext (ModularCurve.diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply M H ρr hρrΓ
      (fun g _ f₁ f₂ f₃ f₄ _ _ _ _ c hc h₁ h₂ h₃ h₄ hs₁ hs₂ h₀ h₀' =>
        hρslash g f₁ f₂ f₃ f₄ c hc h₁ h₂ h₃ h₄ hs₁ hs₂ h₀ h₀') d γ hγ x)
  obtain ⟨σC, hσC⟩ := ModularCurve.exists_algEquiv_laurentBaseChange_cover ℂ F (ρr γ)
  have hi := complexFourierEmbedding_intertwines ι F (diamondAutHBar M H d) σC (ρr γ)
    hrat (fun x => Subtype.ext (hσC x))
  refine ⟨σC, hi, fun z => D.ofAlgAut_smul_pt_eq_pt_inv_smul M H σC (γ : SL(2, ℤ)) γ.2 ?_ z⟩
  intro k f g pf pg hf hg hg0
  let v : F := ⟨intSeriesC ℚ pf / intSeriesC ℚ pg, div_mem_qExpFunctionFieldC f g hf hg hg0⟩
  obtain ⟨y, hy, hbar, hC⟩ := (heckeDiamondInputsHAll M H).isDiamondAutHBar d
    k f g pf pg hf hg hg0 γ.val γ.2 hγ
  have heq : diamondAutHBar M H d (rationalSeries F ℚbar v) = rationalSeries F ℚbar ⟨y, hy⟩ :=
    Subtype.ext hbar
  have hComplex : σC (rationalSeries F ℂ v) = rationalSeries F ℂ ⟨y, hy⟩ := by
    have key := hi (rationalSeries F ℚbar v)
    rw [heq, complexFourierEmbedding_rationalSeries, complexFourierEmbedding_rationalSeries] at key
    exact key.symm
  change (σC (rationalSeries F ℂ v) : LaurentSeries ℂ) * _ = _
  rw [hComplex]
  exact hC

open scoped Pointwise in
/-- Comapping a complex place along the coefficient map commutes with the two
diamond actions when their function-field automorphisms intertwine. -/
theorem complexFourierEmbedding_comap_smul
    (σ : laurentBaseChange ℚbar K ≃ₐ[ℚbar] laurentBaseChange ℚbar K)
    (τ : laurentBaseChange ℂ K ≃ₐ[ℂ] laurentBaseChange ℂ K)
    (h : ∀ x, complexFourierEmbedding ι K (σ x) = τ (complexFourierEmbedding ι K x))
    (v : Place ℂ (laurentBaseChange ℂ K)) :
    (τ • v).toValuationSubring.comap (complexFourierEmbedding ι K) =
      σ • (v.toValuationSubring.comap (complexFourierEmbedding ι K)) := by
  ext x
  rw [ValuationSubring.mem_comap, Place.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_comap]
  change τ.symm (complexFourierEmbedding ι K x) ∈ v.toValuationSubring ↔
    complexFourierEmbedding ι K (σ.symm x) ∈ v.toValuationSubring
  have he := h (σ.symm x)
  rw [AlgEquiv.apply_symm_apply] at he
  rw [he, AlgEquiv.symm_apply_apply]

/-- The arithmetic and complex Picard actions commute with the same conorm used for
the two degeneracy maps. -/
theorem complexFourierPicardConorm_smul (hK : FourierFieldGenerators K)
    (σ : laurentBaseChange ℚbar K ≃ₐ[ℚbar] laurentBaseChange ℚbar K)
    (τ : laurentBaseChange ℂ K ≃ₐ[ℂ] laurentBaseChange ℂ K)
    (h : ∀ x, complexFourierEmbedding ι K (σ x) = τ (complexFourierEmbedding ι K x))
    (x : Pic0 ℚbar (laurentBaseChange ℚbar K)) :
    complexFourierPicardConorm ι K hK (σ • x) = τ • complexFourierPicardConorm ι K hK x := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.smul_mk, complexFourierPicardConorm_mk, complexFourierPicardConorm_mk, Pic0.smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change complexFourierDivisorConorm ι K hK (σ • (D : Divisor ℚbar (laurentBaseChange ℚbar K))) =
    τ • (complexFourierDivisorConorm ι K hK D)
  unfold complexFourierDivisorConorm
  simp only [Divisor.smul_def, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  symm
  apply eq_complexFourierPlaceLift ι K hK
  change (τ • complexFourierPlaceLift ι K hK v).toValuationSubring.comap (complexFourierEmbedding ι K) =
    (σ • v).toValuationSubring
  rw [complexFourierEmbedding_comap_smul ι K σ τ h, complexFourierPlaceLift_comap,
    Place.smul_toValuationSubring]

/-- Compatibility with the inverse diamond on the arithmetic Picard group. -/
theorem complexFourierPicardConorm_inverseDiamond (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d : (ZMod M)ˣ) (τ : laurentBaseChange ℂ (xHFunctionField M H) ≃ₐ[ℂ]
      laurentBaseChange ℂ (xHFunctionField M H))
    (h : ∀ x, complexFourierEmbedding ι (xHFunctionField M H) (diamondAutHBar M H d x) =
      τ (complexFourierEmbedding ι (xHFunctionField M H) x))
    (x : JH M H) :
    let c := complexFourierPicardConorm ι (xHFunctionField M H) (intermediateFourierFieldGenerators M H)
    c (diamondHBar M H d⁻¹ x) = τ⁻¹ • c x := by
  let δ := diamondAutHBar M H d
  obtain ⟨hmul, hone⟩ := diamondAutHBar_mul_and_diamondAutHBar_one M H
  have hd : diamondAutHBar M H d⁻¹ = δ⁻¹ := calc
    diamondAutHBar M H d⁻¹ = δ⁻¹ * (δ * diamondAutHBar M H d⁻¹) := by
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = δ⁻¹ := by rw [show δ = diamondAutHBar M H d from rfl, ← hmul, mul_inv_cancel, hone, mul_one]
  rw [diamondHBar_apply, hd]
  apply complexFourierPicardConorm_smul ι _
  intro y
  change complexFourierEmbedding ι (xHFunctionField M H) (δ.symm y) =
    τ.symm (complexFourierEmbedding ι (xHFunctionField M H) y)
  have he := h (δ.symm y)
  change complexFourierEmbedding ι (xHFunctionField M H) (δ (δ.symm y)) =
    τ (complexFourierEmbedding ι (xHFunctionField M H) (δ.symm y)) at he
  rw [δ.apply_symm_apply] at he
  apply τ.injective
  rw [τ.apply_symm_apply]
  exact he.symm

#print axioms exists_complexDiamond
#print axioms complexFourierEmbedding_comap_smul
#print axioms complexFourierPicardConorm_smul
#print axioms complexFourierPicardConorm_inverseDiamond

end
end Paper60.OggHecke
