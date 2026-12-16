import CheckIntersectionProjections

/-! # Native places on the Hecke source

The level-`N * ℓ` subgroup is the inverse image of the diamond subgroup
at level N. Its analytic Fourier comparison supplies an equivalence even
at the cusps. The dictionary determines both projections on the interior.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open CongruenceSubgroup Paper60.GonalityBridge Paper60.Hecke
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Pointwise

noncomputable section

private theorem exists_sourcePoint_of_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (Γ Γ' : Subgroup SL(2, ℤ)) (F : IntermediateField ℚ (LaurentSeries ℚ))
    (h : Γ = gammaDelta M H) (h' : Γ' = CohCarrier.GammaH M H)
    (hF : F = xHFunctionField M H) :
    ∃ e : Place ℂ (laurentBaseChange ℂ F) ≃ Analytic.Curve Γ,
      ∀ (D : ComplexPlaceDictionaryOf Γ' F) (z : ℍ),
        e (D.pt z) = ofQuotient (Quotient.mk'' z) := by
  subst Γ Γ' F
  let : CompactSpace (Analytic.Curve (gammaDelta M H)) :=
    (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  refine ⟨(analyticToNativePlaceEquiv (analyticFourierEquiv M H)).symm, fun D z => ?_⟩
  rw [← analyticFourierPlace_eq M H D, Equiv.symm_apply_apply]

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]
   (hg : ¬ ℓ ∣ N)

local instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
local notation "Γ₀" => CohCarrier.GammaH N Δ
local notation "Γℓ" => Γ₀ ⊓ Gamma0 (N * ℓ)
local notation "F₀" => xHFunctionField N Δ
local notation "Fℓ" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)
local notation "Lc" => laurentBaseChange ℂ Fℓ
local notation "Fc" => laurentBaseChange ℂ F₀
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "S" => Analytic.projectiveGroup (sourceGroup N ℓ Δ)
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "hInt" => complexHecke_isIntegral N Δ ℓ

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

include hg in
private theorem exists_sourcePoint :
    ∃ e : Place ℂ Lc ≃ Y, ∀ (D : ComplexPlaceDictionaryOf Γℓ Fℓ) (z : ℍ),
      e (D.pt z) = ofQuotient (Quotient.mk'' z) := by
  let H := Δ.comap (ZMod.unitsMap (dvd_mul_right N ℓ))
  have h : Γℓ = CohCarrier.GammaH (N * ℓ) H :=
    CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap N ℓ Δ
  exact exists_sourcePoint_of_eq (N * ℓ) H _ _ _
    ((heckeSourceGroup hg).trans (h.trans (gammaH_eq_gammaDelta _ _))) h
    (xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap N ℓ Δ)

/-- Every native place of the top field gives a point of the compact
analytic source. -/
def heckeSourcePoint (hg : ¬ ℓ ∣ N) : Place ℂ Lc ≃ Y :=
  (exists_sourcePoint N Δ ℓ hg).choose

theorem heckeSourcePoint_pt (D : ComplexPlaceDictionaryOf Γℓ Fℓ) (z : ℍ) :
    heckeSourcePoint N Δ ℓ hg (D.pt z) = ofQuotient (Quotient.mk'' z) :=
  (exists_sourcePoint N Δ ℓ hg).choose_spec D z

private theorem heckeInteriorPlace_cast_eq
    {Γ Γ' : Subgroup SL(2, ℤ)} {F : IntermediateField ℚ (LaurentSeries ℚ)}
    (h : Γ = Γ') (D : ComplexPlaceDictionaryOf Γ F) (z : ℍ) :
    heckeInteriorPlace (h ▸ D) (Quotient.mk'' z) = D.pt z := by
  subst Γ'
  rfl

theorem heckeSourcePoint_interior (D : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (q : MulAction.orbitRel.Quotient S ℍ) :
    heckeSourcePoint N Δ ℓ hg
      (heckeInteriorPlace ((heckeSourceGroup (Δ := Δ) hg).symm ▸ D) q) = ofQuotient q := by
  induction q using Quotient.inductionOn' with
  | h z => rw [heckeInteriorPlace_cast_eq, heckeSourcePoint_pt]

/-- The noncuspidal native places, expressed without choosing a dictionary. -/
def heckeSourceInterior : Set (Place ℂ Lc) :=
  {W | ∃ (D : ComplexPlaceDictionaryOf Γℓ Fℓ) (z : ℍ), D.pt z = W}

include hg in
theorem finite_compl_heckeSourceInterior :
    ((heckeSourceInterior N Δ ℓ)ᶜ).Finite := by
  classical
  have : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let e := heckeSourcePoint N Δ ℓ hg
  have hT : ModularGroup.T ∈ Γℓ := by
    refine ⟨translation_mem_GammaH N Δ, ?_⟩
    change ModularGroup.T ∈ Gamma0 (N * ℓ)
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    exact dvd_zero _
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf Γℓ hT Fℓ rfl
  refine ((Set.finite_range (ofCusp (Γ := S))).image e.symm).subset ?_
  intro W hW
  cases h : e W with
  | ofCusp c => exact ⟨_, ⟨c, rfl⟩, h ▸ e.symm_apply_apply W⟩
  | ofQuotient q =>
    exfalso
    revert h
    induction q using Quotient.inductionOn' with
    | h z =>
      intro h
      exact hW ⟨D, z, e.injective ((heckeSourcePoint_pt N Δ ℓ hg D z).trans h.symm)⟩

theorem heckeSourcePoint_injOn :
    Set.InjOn (heckeSourcePoint N Δ ℓ hg) (heckeSourceInterior N Δ ℓ) :=
  (heckeSourcePoint N Δ ℓ hg).injective.injOn

local notation "E" => analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)

theorem heckeSourcePoint_first (W : Place ℂ Lc) (hW : W ∈ heckeSourceInterior N Δ ℓ) :
    firstProjection N ℓ Δ (heckeSourcePoint N Δ ℓ hg W) =
      (E).symm (Place.restrictAlong α (hInt α) W) := by
  obtain ⟨D, z, rfl⟩ := hW
  obtain ⟨D₀⟩ := ModularCurve.exists_complexPlaceDictionaryOf Γ₀ (translation_mem_GammaH N Δ) F₀ rfl
  rw [heckeSourcePoint_pt, heckeFirstProjection_interior, heckeRestrictAlong_alpha D₀ D,
    ← analyticFourierPlace_eq N Δ D₀, Equiv.symm_apply_apply]

theorem heckeSourcePoint_second (W : Place ℂ Lc) (hW : W ∈ heckeSourceInterior N Δ ℓ) :
    secondProjection N ℓ Δ hg (heckeSourcePoint N Δ ℓ hg W) =
      (E).symm (Place.restrictAlong β (hInt β) W) := by
  obtain ⟨D, z, rfl⟩ := hW
  obtain ⟨D₀⟩ := ModularCurve.exists_complexPlaceDictionaryOf Γ₀ (translation_mem_GammaH N Δ) F₀ rfl
  rw [heckeSourcePoint_pt, heckeSecondProjection_interior, ← heckeDiagonalScale_smul,
    (heckeRestrictAlong_beta D₀ D (complexHecke_betaDefined N Δ ℓ) (hInt β) z).1,
    ← analyticFourierPlace_eq N Δ D₀, Equiv.symm_apply_apply]

private theorem translated_restrictAlong (v : Analytic.Aut (gammaDelta N Δ))
    (φ : Fc →ₐ[ℂ] Lc) (W : Place ℂ Lc) :
    (E).symm (Place.restrictAlong (φ.comp (analyticAutComplex N Δ v).toAlgHom) (hInt _) W) =
      v ((E).symm (Place.restrictAlong φ (hInt φ) W)) := by
  let a := analyticAutComplex N Δ v
  have he : Place.restrictAlong (φ.comp a.toAlgHom) (hInt _) W =
      a⁻¹ • Place.restrictAlong φ (hInt φ) W := by
    apply Place.ext
    ext x
    change φ (a x) ∈ W.toValuationSubring ↔
      x ∈ (a⁻¹ • Place.restrictAlong φ (hInt φ) W).toValuationSubring
    rw [Place.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    rfl
  apply (E).injective
  rw [Equiv.apply_symm_apply, analyticAutComplex_place, Equiv.apply_symm_apply]
  exact he

theorem heckeSourcePoint_firstTranslated (u : Analytic.Aut (gammaDelta N Δ))
    (W : Place ℂ Lc) (hW : W ∈ heckeSourceInterior N Δ ℓ) :
    u (firstProjection N ℓ Δ (heckeSourcePoint N Δ ℓ hg W)) =
      (E).symm (Place.restrictAlong (firstTranslatedProjection N Δ ℓ u) (hInt _) W) := by
  rw [heckeSourcePoint_first N Δ ℓ hg W hW]
  exact (translated_restrictAlong N Δ ℓ u α W).symm

theorem heckeSourcePoint_secondTranslated (v : Analytic.Aut (gammaDelta N Δ))
    (W : Place ℂ Lc) (hW : W ∈ heckeSourceInterior N Δ ℓ) :
    v (secondProjection N ℓ Δ hg (heckeSourcePoint N Δ ℓ hg W)) =
      (E).symm (Place.restrictAlong (translatedProjection N Δ ℓ v) (hInt _) W) := by
  rw [heckeSourcePoint_second N Δ ℓ hg W hW]
  exact (translated_restrictAlong N Δ ℓ v β W).symm

#print axioms heckeSourcePoint_firstTranslated
#print axioms heckeSourcePoint_secondTranslated

#print axioms heckeSourcePoint_pt
#print axioms heckeSourcePoint_interior
#print axioms finite_compl_heckeSourceInterior
#print axioms heckeSourcePoint_injOn
#print axioms heckeSourcePoint_first
#print axioms heckeSourcePoint_second

end
end Paper60.OggPort
