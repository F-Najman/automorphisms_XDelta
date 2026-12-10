import Paper60.X13ModelWork.SexticExtension.Result
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.FieldTheory.IntermediateField.Adjoin.PrimitiveElement
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite

/-!
# `ℂ(X₁(13)) = ℂ(x, y)` (stage `DegreeAndGeneration`, parent P12)

`X₁(13) = Paper60.Analytic.Curve (Gamma1 13)`. `xMero`, `yMero` are the CompactDescent
meromorphic functions with pullbacks `xCoord = U13` and `yCoord` to `ℍ`.

1. **The map `x : X₁(13) → ℙ¹`.** `xMero` is holomorphic as a map to the Riemann sphere and
   nonconstant, so it is a finite holomorphic map `xMap` (TauCeti
   `FiniteHolomorphicMap.ofMDifferentiable`).
2. **`deg x = 2`.** The fibre over `∞` is `{∞, 5/13}` (CuspDivisor). At a pole the order of a
   nonconstant meromorphic function is minus its local multiplicity (TauCeti
   `order_eq_neg_localMultiplicity`), and both orders are `-1`. The degree is the fibre sum of
   local multiplicities (`degree_eq_fiber_sum`), so it is `1 + 1 = 2`.
3. **The embedding `ℂ(X) → ℂ(X₁(13))`.** TauCeti's pullback `comapₐ xMap ∘ ratFuncEquiv` is the
   embedding `ratFuncToX13 : X ↦ xMero` from SexticExtension (`comap_ratFuncEquiv_eq`).
   It defines the `ℂ(X)`-algebra structure `ratFuncAlgebra` on `ℂ(X₁(13))`.
4. **Upper bound.** Every meromorphic function on `X₁(13)` has degree `≤ deg x = 2` over `ℂ(X)`
   (TauCeti `natDegree_minpoly_ratFunc_le`, Forster §8).
5. **Generation.** `yMero ∉ ℂ(x)` (SexticExtension), so its minimal polynomial has degree
   exactly `2`, the maximum. By the primitive element criterion `ℂ(X)⟮yMero⟯ = ℂ(X₁(13))`,
   `[ℂ(X₁(13)) : ℂ(X)] = 2`, `ℂ⟮xMero, yMero⟯ = ⊤` and `[ℂ(X₁(13)) : ℂ⟮xMero⟯] = 2`.
6. **Model.** `ℂ(X)[T]/(T² − f₁₃) ≃ₐ[ℂ(X)] ℂ(X₁(13))`, `T ↦ yMero`.
-/

namespace Paper60.X13ModelWork.DegreeAndGeneration

open Polynomial IntermediateField
open Paper60.X13ModelWork.CompactDescent Paper60.X13ModelWork.CuspDivisor
open Paper60.X13ModelWork.SexticExtension Paper60.IndependentWork
open TauCeti.RiemannSurface CongruenceSubgroup Subgroup.CompactifiedQuotient

noncomputable section

/-- The compact modular curve `X₁(13)`. -/
abbrev X13 : Type := Paper60.Analytic.Curve (Gamma1 13)

/-- `X₁(13)` is compact: `Γ₁(13)` has finite index, so its image in `PSL₂(ℝ)` is cofinite
(TauCeti `isCofinite_map_sl2zToPSL2R`, `IsCofinite.compactSpace_compactifiedQuotient`). -/
instance compactSpace_X13 : CompactSpace X13 :=
  (Gamma1 13).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-! ## 1. `xMero` as a finite holomorphic map to the Riemann sphere -/

/-- `xMero` takes two distinct values: `∞` at the cusp `∞`, a finite value at `i`. -/
theorem xMero_nonconstant : ∃ P Q : X13, xMero P ≠ xMero Q :=
  ⟨cuspInfty, ofQuotient (Quotient.mk _ UpperHalfPlane.I), by
    rw [(xMero_eq_infty_iff cuspInfty).2 (Or.inl rfl), xMero_ofQuotient_mk]
    exact (OnePoint.coe_ne_infty _).symm⟩

/-- The holomorphic map `x : X₁(13) → ℙ¹`. -/
def xMap : FiniteHolomorphicMap X13 (OnePoint ℂ) :=
  FiniteHolomorphicMap.ofMDifferentiable xMero.mdifferentiable xMero_nonconstant

@[simp] theorem coe_xMap : ⇑xMap = ⇑xMero := rfl

/-! ## 2. `deg x = 2` -/

/-- A simple pole has local multiplicity one. -/
theorem localMultiplicity_xMero_of_order {P : X13} (hP : xMero P = OnePoint.infty)
    (ho : MeromorphicFunction.order P xMero = ((-1 : ℤ) : WithTop ℤ)) :
    localMultiplicity (⇑xMero) P = 1 := by
  have h := MeromorphicFunction.order_eq_neg_localMultiplicity xMero_nonconstant hP
  rw [ho] at h
  have h' : (-1 : ℤ) = -(localMultiplicity (⇑xMero) P : ℤ) := by exact_mod_cast h
  omega

theorem localMultiplicity_cuspInfty : localMultiplicity (⇑xMero) cuspInfty = 1 :=
  localMultiplicity_xMero_of_order ((xMero_eq_infty_iff _).2 (Or.inl rfl)) order_xMero_cuspInfty

theorem localMultiplicity_cuspFive : localMultiplicity (⇑xMero) cuspFive = 1 :=
  localMultiplicity_xMero_of_order ((xMero_eq_infty_iff _).2 (Or.inr rfl)) order_xMero_cuspFive

/-- The fibre of `x` over `∞` is `{∞, 5/13}`. -/
theorem xMap_preimage_infty : ⇑xMap ⁻¹' {OnePoint.infty} = {cuspInfty, cuspFive} := by
  ext P
  simp [xMero_eq_infty_iff]

/-- **`deg x = 2`**: the fibre over `∞` consists of two simple poles. -/
theorem degree_xMap : degree xMap = 2 := by
  classical
  rw [degree_eq_fiber_sum xMap OnePoint.infty]
  have hfs : (xMap.finite_fiber OnePoint.infty).toFinset = {cuspInfty, cuspFive} := by
    ext P
    simp [xMero_eq_infty_iff]
  rw [hfs, Finset.sum_pair cuspInfty_ne_cuspFive]
  simp only [coe_xMap, localMultiplicity_cuspInfty, localMultiplicity_cuspFive]

/-! ## 3. The embedding `ℂ(X) → ℂ(X₁(13))` -/

/-- Two `ℂ`-algebra maps out of `ℂ(X)` agreeing on `X` are equal. -/
theorem ratFunc_algHom_ext {L : Type*} [Field L] [Algebra ℂ L] {φ ψ : RatFunc ℂ →ₐ[ℂ] L}
    (h : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  have hp : φ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)) =
      ψ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)) :=
    Polynomial.algHom_ext (by simpa [RatFunc.algebraMap_X] using h)
  have hp' (p : ℂ[X]) : φ (algebraMap ℂ[X] (RatFunc ℂ) p) = ψ (algebraMap ℂ[X] (RatFunc ℂ) p) := by
    simpa using congrArg (fun χ ↦ χ p) hp
  ext r
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hp', hp']

/-- TauCeti's pullback `ℂ(X) ≅ M(ℙ¹) → M(X₁(13))` along `x` is `ratFuncToX13`, `X ↦ xMero`. -/
theorem comap_ratFuncEquiv_eq :
    (MeromorphicFunction.comapₐ xMap xMap.holomorphic xMap.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom = ratFuncToX13 := by
  refine ratFunc_algHom_ext ?_
  rw [ratFuncToX13_X]
  refine MeromorphicFunction.ext fun P ↦ ?_
  simp [MeromorphicFunction.ratFuncEquiv_X]

/-- The `ℂ(X)`-algebra structure on `ℂ(X₁(13))` given by `X ↦ xMero`. -/
abbrev ratFuncAlgebra : Algebra (RatFunc ℂ) FX13 := ratFuncToX13.toRingHom.toAlgebra

attribute [local instance] ratFuncAlgebra

theorem algebraMap_eq_ratFuncToX13 : algebraMap (RatFunc ℂ) FX13 = ratFuncToX13.toRingHom := rfl

theorem algebraMap_eq_comap : algebraMap (RatFunc ℂ) FX13 =
    ((MeromorphicFunction.comapₐ xMap xMap.holomorphic xMap.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom).toRingHom := by
  rw [comap_ratFuncEquiv_eq]; rfl

theorem range_algebraMap : Set.range (algebraMap (RatFunc ℂ) FX13) = (ℂ⟮xMero⟯ : Set FX13) := by
  ext z
  exact mem_range_ratFuncToX13_iff z

/-! ## 4. Upper bound and generation -/

theorem isIntegral_ratFunc (f : FX13) : IsIntegral (RatFunc ℂ) f :=
  MeromorphicFunction.isIntegral_ratFunc xMap f algebraMap_eq_comap

instance : Algebra.IsAlgebraic (RatFunc ℂ) FX13 :=
  ⟨fun f ↦ (isIntegral_ratFunc f).isAlgebraic⟩

/-- **Every meromorphic function on `X₁(13)` has degree at most two over `ℂ(x)`.** -/
theorem natDegree_minpoly_le_two (f : FX13) : (minpoly (RatFunc ℂ) f).natDegree ≤ 2 := by
  have h := MeromorphicFunction.natDegree_minpoly_ratFunc_le xMap f algebraMap_eq_comap
  rwa [degree_xMap] at h

theorem yMero_notMem_range : yMero ∉ Set.range (algebraMap (RatFunc ℂ) FX13) := by
  rintro ⟨r, hr⟩
  exact yMero_notMem_adjoin ((mem_range_ratFuncToX13_iff _).1 ⟨r, hr⟩)

theorem natDegree_minpoly_yMero : (minpoly (RatFunc ℂ) yMero).natDegree = 2 := by
  have h1 : (minpoly (RatFunc ℂ) yMero).natDegree ≠ 1 := fun h ↦
    yMero_notMem_range (minpoly.natDegree_eq_one_iff.1 h)
  have h0 := minpoly.natDegree_pos (isIntegral_ratFunc yMero)
  have h2 := natDegree_minpoly_le_two yMero
  omega

/-- **`ℂ(X)⟮yMero⟯ = ℂ(X₁(13))`.** -/
theorem adjoin_yMero_eq_top : (RatFunc ℂ)⟮yMero⟯ = ⊤ := by
  refine (Field.adjoin_simple_eq_top_iff_forall_natDegree_minpoly_le yMero).2 fun f ↦ ?_
  rw [natDegree_minpoly_yMero]
  exact natDegree_minpoly_le_two f

instance : FiniteDimensional (RatFunc ℂ) FX13 := by
  have hfin := IntermediateField.adjoin.finiteDimensional (isIntegral_ratFunc yMero)
  rw [adjoin_yMero_eq_top] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- **`[ℂ(X₁(13)) : ℂ(X)] = 2`** for the embedding `X ↦ xMero`. -/
theorem finrank_ratFunc : Module.finrank (RatFunc ℂ) FX13 = 2 := by
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq (RatFunc ℂ) yMero).1
    adjoin_yMero_eq_top, natDegree_minpoly_yMero]

/-- **`ℂ(X₁(13)) = ℂ(xMero, yMero)`** as an intermediate field over `ℂ`. -/
theorem adjoin_xMero_yMero_eq_top : ℂ⟮xMero, yMero⟯ = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro f -
  have hf : f ∈ (RatFunc ℂ)⟮yMero⟯ := by rw [adjoin_yMero_eq_top]; trivial
  induction hf using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact subset_adjoin ℂ _ (by simp)
  | algebraMap r =>
    have hr : algebraMap (RatFunc ℂ) FX13 r ∈ ℂ⟮xMero⟯ := (mem_range_ratFuncToX13_iff _).1 ⟨r, rfl⟩
    exact adjoin.mono ℂ {xMero} {xMero, yMero} (by simp) hr
  | add z w _ _ hz hw => exact add_mem hz hw
  | inv z _ hz => exact inv_mem hz
  | mul z w _ _ hz hw => exact mul_mem hz hw

/-- `ℂ⟮xMero⟯⟮yMero⟯ = ℂ(X₁(13))` over `ℂ⟮xMero⟯`. -/
theorem adjoin_adjoin_eq_top : ℂ⟮xMero⟯⟮yMero⟯ = ⊤ := by
  apply IntermediateField.restrictScalars_injective ℂ
  rw [restrictScalars_top, adjoin_simple_adjoin_simple, adjoin_xMero_yMero_eq_top]

/-- **`[ℂ(X₁(13)) : ℂ⟮xMero⟯] = 2`.** -/
theorem finrank_adjoin_xMero : Module.finrank ℂ⟮xMero⟯ FX13 = 2 := by
  rw [← finrank_top', ← adjoin_adjoin_eq_top, finrank_adjoin_yMero]

/-! ## 5. The function field as `ℂ(X)[T]/(T² − f₁₃)` -/

/-- `T² − f₁₃(X)` over `ℂ(X)`. -/
def sexticPoly : (RatFunc ℂ)[X] :=
  X ^ 2 - C (algebraMap ℂ[X] (RatFunc ℂ) (SmallX1Models.f13Poly ℂ))

theorem sexticPoly_monic : sexticPoly.Monic := monic_X_pow_sub_C _ two_ne_zero

theorem natDegree_sexticPoly : sexticPoly.natDegree = 2 := by
  rw [sexticPoly, natDegree_X_pow_sub_C]

theorem aeval_sexticPoly : aeval yMero sexticPoly = 0 := by
  simp only [sexticPoly, map_sub, map_pow, aeval_X, aeval_C, algebraMap_eq_ratFuncToX13,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ratFuncToX13_algebraMap, yMero_sq_eq_aeval]
  exact sub_self _

/-- The minimal polynomial of `yMero` over `ℂ(X)` is `T² − f₁₃(X)`. -/
theorem minpoly_yMero_ratFunc : minpoly (RatFunc ℂ) yMero = sexticPoly :=
  (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (isIntegral_ratFunc yMero)) sexticPoly_monic
    (minpoly.dvd _ _ aeval_sexticPoly)
    (by rw [natDegree_sexticPoly, natDegree_minpoly_yMero])).symm

/-- **The function field of `X₁(13)` is that of `y² = f₁₃(x)`**:
`ℂ(X)[T]/(T² − f₁₃) ≃ₐ[ℂ(X)] ℂ(X₁(13))`, `X ↦ xMero`, `T ↦ yMero`. -/
def modelEquiv : AdjoinRoot sexticPoly ≃ₐ[RatFunc ℂ] FX13 :=
  ((AdjoinRoot.algEquivOfEq (RatFunc ℂ) _ _ minpoly_yMero_ratFunc).symm.trans
    (adjoinRootEquivAdjoin (RatFunc ℂ) (isIntegral_ratFunc yMero))).trans
    ((IntermediateField.equivOfEq adjoin_yMero_eq_top).trans IntermediateField.topEquiv)

theorem modelEquiv_root : modelEquiv (AdjoinRoot.root sexticPoly) = yMero := by
  simp only [modelEquiv, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_symm,
    AdjoinRoot.algEquivOfEq_root, adjoinRootEquivAdjoin_apply_root]
  rfl

theorem modelEquiv_of (r : RatFunc ℂ) :
    modelEquiv (AdjoinRoot.of sexticPoly r) = ratFuncToX13 r := by
  rw [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]; rfl

/-! ## 6. Endpoint -/

/-- **Stage `DegreeAndGeneration`.** On the actual compact curve `X₁(13) = Analytic.Curve (Gamma1 13)`
(compact by `compactSpace_X13`), with `x = xMero`, `y = yMero` from CompactDescent:

1. `x` is the holomorphic map `xMap : X₁(13) → ℙ¹`; its fibre over `∞` is `{∞, 5/13}`, both
   points with local multiplicity `1`, so `deg x = 2`.
2. The embedding `ℂ(X) → ℂ(X₁(13))` is `ratFuncToX13 : X ↦ xMero`; it equals TauCeti's pullback
   `comapₐ xMap ∘ ratFuncEquiv` along `x`, and its range is `ℂ⟮xMero⟯`.
3. For the `ℂ(X)`-algebra structure `ratFuncAlgebra` given by that embedding: every
   `f ∈ ℂ(X₁(13))` has degree `≤ 2`, the minimal polynomial of `y` is `T² − f₁₃(X)`,
   `[ℂ(X₁(13)) : ℂ(X)] = 2`, `ℂ(X)⟮y⟯ = ℂ(X₁(13))`, and there is a `ℂ(X)`-algebra isomorphism
   `ℂ(X)[T]/(T² − f₁₃) ≃ ℂ(X₁(13))` with `T ↦ y` and `X ↦ x`.
4. `[ℂ(X₁(13)) : ℂ⟮x⟯] = 2`, `ℂ⟮x⟯⟮y⟯ = ℂ(X₁(13))` and `ℂ⟮x, y⟯ = ℂ(X₁(13))` over `ℂ`. -/
theorem result :
    ⇑xMap = ⇑xMero ∧
    ⇑xMap ⁻¹' {OnePoint.infty} = {cuspInfty, cuspFive} ∧
    localMultiplicity (⇑xMero) cuspInfty = 1 ∧ localMultiplicity (⇑xMero) cuspFive = 1 ∧
    degree xMap = 2 ∧
    (MeromorphicFunction.comapₐ xMap xMap.holomorphic xMap.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom = ratFuncToX13 ∧
    ratFuncToX13 RatFunc.X = xMero ∧
    (∀ z : FX13, (∃ r, ratFuncToX13 r = z) ↔ z ∈ ℂ⟮xMero⟯) ∧
    yMero ^ 2 = aeval xMero (SmallX1Models.f13Poly ℂ) ∧
    (letI := ratFuncAlgebra;
      algebraMap (RatFunc ℂ) FX13 = ratFuncToX13.toRingHom ∧
      (∀ f : FX13, (minpoly (RatFunc ℂ) f).natDegree ≤ 2) ∧
      minpoly (RatFunc ℂ) yMero =
        X ^ 2 - C (algebraMap ℂ[X] (RatFunc ℂ) (SmallX1Models.f13Poly ℂ)) ∧
      Module.finrank (RatFunc ℂ) FX13 = 2 ∧
      (RatFunc ℂ)⟮yMero⟯ = ⊤ ∧
      ∃ e : AdjoinRoot (X ^ 2 - C (algebraMap ℂ[X] (RatFunc ℂ) (SmallX1Models.f13Poly ℂ)))
          ≃ₐ[RatFunc ℂ] FX13,
        e (AdjoinRoot.root _) = yMero ∧ ∀ r, e (AdjoinRoot.of _ r) = ratFuncToX13 r) ∧
    Module.finrank ℂ⟮xMero⟯ FX13 = 2 ∧
    ℂ⟮xMero⟯⟮yMero⟯ = ⊤ ∧
    ℂ⟮xMero, yMero⟯ = ⊤ :=
  ⟨coe_xMap, xMap_preimage_infty, localMultiplicity_cuspInfty, localMultiplicity_cuspFive,
    degree_xMap, comap_ratFuncEquiv_eq, ratFuncToX13_X, mem_range_ratFuncToX13_iff,
    yMero_sq_eq_aeval,
    ⟨algebraMap_eq_ratFuncToX13, natDegree_minpoly_le_two, minpoly_yMero_ratFunc, finrank_ratFunc,
      adjoin_yMero_eq_top, modelEquiv, modelEquiv_root, modelEquiv_of⟩,
    finrank_adjoin_xMero, adjoin_adjoin_eq_top, adjoin_xMero_yMero_eq_top⟩

end

end Paper60.X13ModelWork.DegreeAndGeneration
