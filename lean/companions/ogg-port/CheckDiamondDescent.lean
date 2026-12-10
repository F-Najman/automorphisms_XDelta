import CheckAnalyticGaloisConjugation
import CheckCyclotomicDiamondTwist

/-! Arithmetic pullback descent for compact analytic diamonds and compositions. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve Paper60.OggHecke Paper60.GonalityBridge
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Manifold MatrixGroups UpperHalfPlane

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fc" => laurentBaseChange ℂ F
local notation "q" => (fun τ : ℍ => ofQuotient (Γ := Analytic.projectiveGroup (gammaDelta N Δ))
  (Quotient.mk'' τ))

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

private theorem complexAut_eq_of_interior_place (a b : Fc ≃ₐ[ℂ] Fc)
    (h : ∀ τ : ℍ, a⁻¹ • analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (q τ) =
      b⁻¹ • analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (q τ)) : a = b := by
  let e := analyticFourierEquiv N Δ
  apply AlgEquiv.ext
  intro f
  apply e.symm.injective
  apply MeromorphicFunction.ext
  apply congrFun
  apply Continuous.ext_on dense_range_ofQuotient
    (e.symm (a f)).continuous (e.symm (b f)).continuous
  rintro _ ⟨z, rfl⟩
  induction z using Quotient.inductionOn' with
  | h τ =>
    let x := q τ
    let P := analyticToNativePlaceEquiv e x
    have hp (t : Fc) : P.ord (a t) = P.ord (b t) := calc
      _ = (a⁻¹ • P).ord t := by
        simpa using (Place.ord_smul a⁻¹ P (a t)).symm
      _ = (b⁻¹ • P).ord t := by rw [h τ]
      _ = _ := by simpa using Place.ord_smul b⁻¹ P (b t)
    have ho (t : Fc) : MeromorphicFunction.order x (e.symm (a t)) =
        MeromorphicFunction.order x (e.symm (b t)) := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [← MeromorphicFunction.coe_ord_place x (by simpa using ht),
          ← MeromorphicFunction.coe_ord_place x (by simpa using ht)]
        congr 1
        rw [← analyticToNativePlaceEquiv_ord e x, ← analyticToNativePlaceEquiv_ord e x,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        exact hp t
    by_cases hfin : e.symm (a f) x = OnePoint.infty
    · have hnot : ¬ 0 ≤ MeromorphicFunction.order x (e.symm (a f)) :=
        fun h0 => MeromorphicFunction.order_nonneg_iff.mp h0 hfin
      have hb : e.symm (b f) x = OnePoint.infty := by
        by_contra hb
        exact hnot ((ho f).symm ▸ MeromorphicFunction.order_nonneg_iff.mpr hb)
      exact hfin.trans hb.symm
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hfin
      have hb := MeromorphicFunction.order_nonneg_iff.mp
        ((ho f) ▸ MeromorphicFunction.order_nonneg_iff.mpr hfin)
      obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.mp hb
      have hm (r : Fc ≃ₐ[ℂ] Fc) :
          e.symm (r (f - algebraMap ℂ Fc c)) =
            e.symm (r f) - algebraMap ℂ (MeromorphicFunction X) c := by
        rw [map_sub, r.commutes, map_sub, e.symm.commutes]
      have hzero : e.symm (a (f - algebraMap ℂ Fc c)) x = (0 : ℂ) := by
        rw [hm, MeromorphicFunction.sub_apply_of_eq_coe hc.symm (by
          rw [MeromorphicFunction.coe_algebraMap]), sub_self]
      have hzero' : e.symm (b (f - algebraMap ℂ Fc c)) x = (0 : ℂ) :=
        MeromorphicFunction.order_pos_iff.mp ((ho _) ▸ MeromorphicFunction.order_pos_iff.mpr hzero)
      rw [hm, MeromorphicFunction.sub_apply_of_eq_coe hd.symm (by
        rw [MeromorphicFunction.coe_algebraMap])] at hzero'
      exact hc.symm.trans ((congrArg OnePoint.some (sub_eq_zero.mp
        (OnePoint.coe_injective hzero'))).symm.trans hd)

/-- The arithmetic pullback of a compact analytic diamond is inverse to its geometric label. -/
theorem analyticDiamond_descends (ι : ℚbar →ₐ[ℚ] ℂ)
    (γ : Gamma0 N) (d : (ZMod N)ˣ) (hd : gamma0UnitMap N γ = d) :
    AnalyticAutDescends N Δ ι (analyticDiamond N Δ γ) ((arithmeticDiamond N Δ d)⁻¹) := by
  have hγ : (((((γ⁻¹ : Gamma0 N) : SL(2, ℤ)) 0 0) : ℤ) : ZMod N) = (d : ZMod N) := by
    rw [upperLeft_eq_inv_lowerRight, map_inv, inv_inv, hd]
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf (CohCarrier.GammaH N Δ)
    (translation_mem_gammaH N Δ) F rfl
  obtain ⟨σ, hσ, hp⟩ := exists_complexDiamond ι N Δ d γ⁻¹ hγ D
  have he : analyticAutComplex N Δ (analyticDiamond N Δ γ) = σ⁻¹ := by
    apply complexAut_eq_of_interior_place N Δ
    intro τ
    rw [← analyticAutComplex_place, analyticDiamond_ofQuotient, inv_inv,
      analyticFourierPlace_eq N Δ D, analyticFourierPlace_eq N Δ D]
    change D.pt ((γ : SL(2, ℤ)) • τ) = SemilinearAut.ofAlgAut σ • D.pt τ
    rw [hp]
    simp
  intro x
  change complexFourierEmbedding ι F ((arithmeticDiamond N Δ d)⁻¹ x) =
    analyticAutComplex N Δ (analyticDiamond N Δ γ) (complexFourierEmbedding ι F x)
  rw [he]
  apply σ.injective
  change σ (complexFourierEmbedding ι F ((arithmeticDiamond N Δ d).symm x)) =
    σ (σ.symm (complexFourierEmbedding ι F x))
  rw [AlgEquiv.apply_symm_apply, ← hσ]
  exact congrArg (complexFourierEmbedding ι F) ((arithmeticDiamond N Δ d).apply_symm_apply x)

/-- Descent is preserved by inverse biholomorphisms. -/
theorem analyticAutDescends_symm (ι : ℚbar →ₐ[ℚ] ℂ)
    {u : Analytic.Aut (gammaDelta N Δ)} {a : Fa ≃ₐ[ℚbar] Fa}
    (hu : AnalyticAutDescends N Δ ι u a) : AnalyticAutDescends N Δ ι u.symm a⁻¹ := by
  intro x
  have hx := hu (a.symm x)
  rw [AlgEquiv.apply_symm_apply] at hx
  rw [hx, AlgEquiv.symm_apply_apply, ← MeromorphicFunction.comapAlgEquiv_symm,
    AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- Pullbacks descend through composition in reverse order. -/
theorem analyticAutDescends_trans (ι : ℚbar →ₐ[ℚ] ℂ)
    {u v : Analytic.Aut (gammaDelta N Δ)} {a b : Fa ≃ₐ[ℚbar] Fa}
    (hu : AnalyticAutDescends N Δ ι u a) (hv : AnalyticAutDescends N Δ ι v b) :
    AnalyticAutDescends N Δ ι (u.trans v) (b.trans a) := by
  intro x
  change complexFourierEmbedding ι F (a (b x)) = _
  rw [hu (b x), hv x, MeromorphicFunction.comapAlgEquiv_trans, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]

/-- The inverse analytic diamond has arithmetic pullback with the direct diamond label. -/
theorem analyticInverseDiamond_descends (ι : ℚbar →ₐ[ℚ] ℂ)
    (γ : Gamma0 N) (d : (ZMod N)ˣ) (hd : gamma0UnitMap N γ = d) :
    AnalyticAutDescends N Δ ι (analyticDiamond N Δ γ).symm (arithmeticDiamond N Δ d) := by
  simpa only [inv_inv] using analyticAutDescends_symm N Δ ι (analyticDiamond_descends N Δ ι γ d hd)

/-- The descended pullback of the curve conjugate `D⁻¹ ∘ u ∘ D`. -/
theorem analyticDiamondConjugate_descends (ι : ℚbar →ₐ[ℚ] ℂ)
    (γ : Gamma0 N) (d : (ZMod N)ˣ) (hd : gamma0UnitMap N γ = d)
    {u : Analytic.Aut (gammaDelta N Δ)} {a : Fa ≃ₐ[ℚbar] Fa}
    (hu : AnalyticAutDescends N Δ ι u a) :
    AnalyticAutDescends N Δ ι (((analyticDiamond N Δ γ).trans u).trans
      (analyticDiamond N Δ γ).symm) ((arithmeticDiamond N Δ d)⁻¹ * a * arithmeticDiamond N Δ d) :=
  analyticAutDescends_trans N Δ ι
    (analyticAutDescends_trans N Δ ι (analyticDiamond_descends N Δ ι γ d hd) hu)
    (analyticInverseDiamond_descends N Δ ι γ d hd)

#print axioms analyticDiamond_descends
#print axioms analyticAutDescends_symm
#print axioms analyticAutDescends_trans
#print axioms analyticInverseDiamond_descends
#print axioms analyticDiamondConjugate_descends

end
end Paper60.OggPort
