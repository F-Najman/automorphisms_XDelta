import CheckTateFaithfulness
import CheckPicardCorrespondenceComposition
import Theorems.Thm_AlgebraicCurve_Divisor_pushforwardAlong_pullbackAlong_of_surjective
import Theorems.Thm_AlgebraicCurve_fundamentalIdentityAlong
import Theorems.Thm_AlgebraicCurve_normFormulaAlong
import Paper60.CurveQuotientGenus
import Definitions.Def_AlgebraicCurve_RegularDifferentials
import Definitions.Def_AlgebraicCurve_DifferentialPushPull
import TauCeti.FieldTheory.FunctionField.Differential.Pullback
import TauCeti.FieldTheory.FunctionField.Differential.Regular
import TauCeti.FieldTheory.FunctionField.Differential.Equivariance
import TauCeti.FieldTheory.FunctionField.Differential.Dimension
import TauCeti.FieldTheory.FunctionField.Different.Tame

noncomputable section

open TauCeti KaehlerDifferential AlgebraicGeometry
open scoped IntermediateField

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace Paper60

private theorem cotrace_regular_reflects {k E F : Type*}
    [Field k] [CharZero k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    (hexE : IsIntegrallyClosedIn k E) (hexF : IsIntegrallyClosedIn k F)
    (η : weilDifferentialSpace k E)
    (hη : (weilDifferentialCotrace k F hE hF η : Module.Dual k (repartitionSpace k F)) ∈
      weilDifferentialFiltration (0 : Divisor k F)) :
    (η : Module.Dual k (repartitionSpace k E)) ∈ weilDifferentialFiltration (0 : Divisor k E) := by
  by_cases hn : η = 0
  · rw [hn]
    exact zero_mem _
  have hnE : (η : Module.Dual k (repartitionSpace k E)) ≠ 0 := by simpa using hn
  have hnF : (weilDifferentialCotrace k F hE hF η : Module.Dual k (repartitionSpace k F)) ≠ 0 := by
    simpa [ZeroMemClass.coe_eq_zero] using hn
  have hdiv := (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor
    hF hexF (weilDifferentialCotrace k F hE hF η).2 hnF _).mp hη
  rw [weilDifferentialDivisor_weilDifferentialCotrace hE hF hexE hexF η hn] at hdiv
  refine (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hE hexE η.2 hnE _).mpr ?_
  rw [WeilDivisor.le_iff]
  intro P
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective (k := k) (F := E) hF P
  change Q.restrict k E = P at hQ
  have hcoeff := WeilDivisor.coeff_le_coeff hdiv Q
  rw [WeilDivisor.coeff_zero,
    WeilDivisor.coeff_add, Divisor.coeff_conorm, hQ] at hcoeff
  rw [WeilDivisor.coeff_zero]
  have htame := (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hE Q).mpr
    (Place.isTame_of_charZero k E Q)
  have he : 0 < (Place.ramificationIdx E Q : ℤ) := by
    exact_mod_cast Place.ramificationIdx_pos E Q
  by_contra! h
  have : 0 ≤ (Place.ramificationIdx E Q : ℤ) *
      (-(weilDifferentialDivisor hE hexE η.2 hnE).coeff P - 1) :=
    mul_nonneg he.le (by omega)
  nlinarith only [hcoeff, htame, this]

private theorem isIntegrallyClosedIn_of_functionField {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) :
    IsIntegrallyClosedIn k F := by
  let : Infinite (Place k F) := Place.infinite hF
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  exact P.isIntegrallyClosedIn_of_degree_eq_one
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)

private theorem eq_of_mem_zpowers_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    {σ τ : F ≃ₐ[k] F} {a : F} (h : σ a = a) (hτ : τ ∈ Subgroup.zpowers σ) :
    τ a = a := by
  let S : Subgroup (F ≃ₐ[k] F) :=
    { carrier := {ρ | ρ a = a}
      mul_mem' := fun {ρ ν} hρ hν => show ρ (ν a) = a by rw [hν, hρ]
      one_mem' := rfl
      inv_mem' := fun {ρ} hρ => ρ.injective (by simpa using hρ.symm) }
  exact (Subgroup.zpowers_le.mpr (show σ ∈ S from h)) hτ

private theorem exists_cotrace_of_fixed {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (σ : F ≃ₐ[k] F) [Finite (Subgroup.zpowers σ)]
    (ω : weilDifferentialSpace k F)
    (hω : weilDifferentialRepresentation k k F σ ω = ω) :
    let E := IntermediateField.fixedField (Subgroup.zpowers σ)
    ∃ η : weilDifferentialSpace k E,
      weilDifferentialCotrace k F (hF.fixedField (Subgroup.zpowers σ)) hF η = ω := by
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  let hE : IsFunctionField k E := hF.fixedField (Subgroup.zpowers σ)
  have hexE := E.val.isIntegrallyClosedIn E.val.injective hexF
  obtain ⟨t, ht⟩ := hE.exists_transcendental
  let y : F := algebraMap E F t
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (algebraMap E F).injective).mpr ht
  have hσy : σ y = y :=
    (IntermediateField.mem_fixedField_iff (Subgroup.zpowers σ) y).mp t.2 σ
      (Subgroup.mem_zpowers σ)
  let : FiniteDimensional k⟮t⟯ E := hE.finiteDimensional_adjoin ht
  let : Algebra.IsSeparable k⟮t⟯ E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hy
  let : Algebra.IsSeparable k⟮y⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hexF hy
  let u := e.symm ω
  have hω' : e (mapSemilinear σ.toAlgHom u) = e u := by
    change kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hexF hy
      (mapSemilinear σ.toAlgHom u) = e u
    rw [kaehlerDifferentialEquivWeilDifferentialOfSeparating_mapSemilinear_self]
    simpa [e, u] using hω
  have hu := e.injective hω'
  obtain ⟨a, ha⟩ : ∃ a : F, a • D k F y = u :=
    ⟨_, by simpa using (kaehlerBasisOfSeparating hy).sum_repr u⟩
  rw [← ha, mapSemilinear_smul, mapSemilinear_D, AlgEquiv.coe_toAlgHom, hσy] at hu
  have hσa : σ a = a :=
    smul_left_injective F (D_ne_zero_of_separating hy) hu
  let b : E := ⟨a, (IntermediateField.mem_fixedField_iff _ _).mpr
    fun τ hτ => eq_of_mem_zpowers_apply hσa hτ⟩
  refine ⟨kaehlerDifferentialEquivWeilDifferentialOfSeparating hE hexE ht (b • D k E t), ?_⟩
  rw [← kaehlerDifferentialEquivWeilDifferentialOfSeparating_map hE hF hexE hexF ht hy]
  change e (map k k E F (b • D k E t)) = ω
  rw [map_smul, map_D, ← algebraMap_smul F]
  change e (a • D k F y) = ω
  rw [ha]
  exact e.apply_symm_apply ω

/-- Regular differentials fixed by a finite-order automorphism have dimension at most
the genus of its quotient. -/
theorem finrank_fixed_regularDifferentials_le_quotientGenus
    {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (σ : F ≃ₐ[k] F) [Finite (Subgroup.zpowers σ)]
    (U : Submodule k (Module.Dual k (repartitionSpace k F)))
    (hreg : U ≤ weilDifferentialFiltration (0 : Divisor k F))
    (hfix : ∀ ω ∈ U, (repartitionRepresentation k k F).dual σ ω = ω) :
    Module.finrank k U ≤ genus k (IntermediateField.fixedField (Subgroup.zpowers σ)) := by
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  let hE : IsFunctionField k E := hF.fixedField (Subgroup.zpowers σ)
  have hexF := isIntegrallyClosedIn_of_functionField hF
  have hexE := isIntegrallyClosedIn_of_functionField hE
  let R := weilDifferentialFiltration (0 : Divisor k E)
  let ι := Submodule.inclusion (weilDifferentialFiltration_le_weilDifferentialSpace
    (0 : Divisor k E))
  let C := (weilDifferentialSpace k F).subtype ∘ₗ weilDifferentialCotrace k F hE hF ∘ₗ ι
  have hle : U ≤ LinearMap.range C := by
    intro w hw
    let ω : weilDifferentialSpace k F := ⟨w,
      weilDifferentialFiltration_le_weilDifferentialSpace _ (hreg hw)⟩
    have hω : weilDifferentialRepresentation k k F σ ω = ω :=
      Subtype.ext (hfix w hw)
    obtain ⟨η, hη⟩ := exists_cotrace_of_fixed hF hexF σ ω hω
    have hηreg : (η : Module.Dual k (repartitionSpace k E)) ∈ R := by
      apply cotrace_regular_reflects hE hF hexE hexF
      exact (congrArg Subtype.val hη).symm ▸ hreg hw
    exact ⟨⟨η, hηreg⟩, congrArg Subtype.val hη⟩
  let : Module.Finite k R := finiteDimensional_weilDifferentialFiltration hE 0
  let : Module.Finite k (LinearMap.range C) :=
    Module.Finite.of_surjective C.rangeRestrict C.surjective_rangeRestrict
  calc
    Module.finrank k U ≤ Module.finrank k (LinearMap.range C) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k R := LinearMap.finrank_range_le C
    _ = genus k E := finrank_weilDifferentialFiltration_zero hE hexE

/-- A curve automorphism that fixes a space of regular differentials of dimension greater
than ((g+1)/2) must be the identity. -/
theorem algEquiv_eq_one_of_fixed_regularDifferentials
    {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) (σ : F ≃ₐ[k] F)
    (U : Submodule k (Module.Dual k (repartitionSpace k F)))
    (hreg : U ≤ weilDifferentialFiltration (0 : Divisor k F))
    (hrank : genus k F + 1 < 2 * Module.finrank k U)
    (hfix : ∀ ω ∈ U, (repartitionRepresentation k k F).dual σ ω = ω) :
    σ = 1 := by
  by_contra hσ
  have := finite_algEquiv_of_two_le_genus hF (isIntegrallyClosedIn_of_functionField hF)
    (fun _ ↦ Nat.cast_injective.injOn) hg
  have hr := finrank_fixed_regularDifferentials_le_quotientGenus hF σ U hreg hfix
  have hquot := twice_genus_automorphismQuotient_le hF hg hσ
  omega

/-- The faithfulness threshold in terms of Kähler differentials regular at every place. -/
theorem algEquiv_eq_one_of_fixed_regularKaehlerDifferentials
    {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) (σ : F ≃ₐ[k] F)
    (U : Submodule k Ω[F⁄k])
    (hreg : ∀ (P : Place k F) ω, ω ∈ U →
      ω ∈ (KaehlerDifferential.map k k P.integers F).range)
    (hrank : genus k F + 1 < 2 * Module.finrank k U)
    (hfix : ∀ ω ∈ U, mapSemilinear σ.toAlgHom ω = ω) :
    σ = 1 := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let : Algebra.IsSeparable k⟮x⟯ F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hex := isIntegrallyClosedIn_of_functionField hF
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
  let C := (weilDifferentialSpace k F).subtype ∘ₗ (e.restrictScalars k).toLinearMap
  have hC : Function.Injective C := Subtype.val_injective.comp e.injective
  let V := U.map C
  have hdim : Module.finrank k U = Module.finrank k V :=
    (Submodule.equivMapOfInjective C hC U).finrank_eq
  refine algEquiv_eq_one_of_fixed_regularDifferentials hF hg σ V ?_ (hdim ▸ hrank) ?_
  · rintro w ⟨ω, hω, rfl⟩
    change (e ω : Module.Dual k (repartitionSpace k F)) ∈ weilDifferentialFiltration 0
    by_cases h : (e ω : Module.Dual k (repartitionSpace k F)) = 0
    · rw [h]
      exact zero_mem _
    refine (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg hF hex (e ω).2 h).mpr ?_
    intro P
    apply (P.mem_range_map_iff_weilDifferentialOrder_nonneg hF hex hx (e ω) h).mp
    change e.symm (e ω) ∈ (KaehlerDifferential.map k k P.integers F).range
    rw [LinearEquiv.symm_apply_apply]
    exact hreg P ω hω
  · rintro w ⟨ω, hω, rfl⟩
    change (repartitionRepresentation k k F).dual σ (e ω).1 = (e ω).1
    have hc := kaehlerDifferentialEquivWeilDifferentialOfSeparating_mapSemilinear_self
      hF hex σ hx ω
    rw [hfix ω hω] at hc
    exact (congrArg Subtype.val hc).symm

private theorem native_regularDifferential_mem_valuationRing_map
    {k F : Type*} [Field k] [Field F] [Algebra k F] (P : TauCeti.Place k F)
    {ω : Ω[F⁄k]} (hω : ω ∈ AlgebraicCurve.regularDifferentials k F) :
    ω ∈ (KaehlerDifferential.map k k P.integers F).range := by
  let Q : AlgebraicCurve.Place k F :=
    ⟨P.integers, P.algebraMap_mem_integers, P.integers_ne_top, inferInstance⟩
  obtain ⟨f, hf, he⟩ := AlgebraicCurve.mem_regularDifferentials_iff.mp hω Q
  let a : P.integers := ⟨f, hf⟩
  let t : P.integers := (IsDiscreteValuationRing.exists_irreducible Q.toValuationSubring).choose
  change ω = f • D k F (t : F) at he
  refine ⟨a • D k P.integers t, ?_⟩
  rw [map_smul, map_D, ← algebraMap_smul F]
  exact he.symm

/-- Faithfulness on a sufficiently large fixed subspace of the native FLT regular
differentials, with the native pullback action. -/
theorem algEquiv_eq_one_of_fixed_nativeRegularDifferentials
    {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) (σ : F ≃ₐ[k] F)
    (U : Submodule k Ω[F⁄k]) (hreg : U ≤ AlgebraicCurve.regularDifferentials k F)
    (hrank : genus k F + 1 < 2 * Module.finrank k U)
    (hfix : ∀ ω ∈ U, AlgebraicCurve.Differential.pullbackAlong σ.toAlgHom ω = ω) :
    σ = 1 :=
  algEquiv_eq_one_of_fixed_regularKaehlerDifferentials hF hg σ U
    (fun P _ hw => native_regularDifferential_mem_valuationRing_map P (hreg hw)) hrank
    (fun ω hw => hfix ω hw)

section NativeTate

open AlgebraicCurve (Pic0 IsCurveOver FiniteAlong SeparableAlong)
open Paper60.OggHecke
open scoped TensorProduct

private theorem finiteAlong_algEquiv {F : Type} [Field F] [Algebra ℂ F]
    (σ : F ≃ₐ[ℂ] F) : FiniteAlong ℂ σ.toAlgHom :=
  RingHom.Finite.of_surjective σ.toAlgHom.toRingHom σ.surjective

private theorem traceAlong_id_apply {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
    (ω : Ω[F⁄ℂ]) :
    AlgebraicCurve.Differential.traceAlong (AlgHom.id ℂ F) ω = ω := by
  have hid : (AlgHom.id ℂ F).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ Function.surjective_id
  have hsep := AlgebraicCurve.separableAlong_of_charZero (AlgHom.id ℂ F) hid
  have hpb : AlgebraicCurve.Differential.pullbackAlong (AlgHom.id ℂ F) ω = ω := by
    change mapSemilinear (AlgHom.id ℂ F) ω = ω
    rw [mapSemilinear_id]
    rfl
  have h := AlgebraicCurve.Differential.traceAlong_smul_pullbackAlong
    (AlgHom.id ℂ F) hsep 1 ω
  rw [one_smul, hpb] at h
  change _ = Algebra.trace F F 1 • ω at h
  simpa only [Algebra.trace_self_apply, one_smul] using h

/-- A nonidentity automorphism of a complex function field of genus at least two fixes
a subspace of rank at most (g+1) on the coefficient-extended native Tate module. -/
theorem finrank_fixed_nativeJacobianTate_le
    (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F)
    (hg : 2 ≤ TauCeti.genus ℂ F) (σ : F ≃ₐ[ℂ] F) (hσ : σ ≠ 1)
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k] :
    Module.finrank k (((TateModule.rep p (Pic0 ℂ F) (AddMonoid.End (Pic0 ℂ F))
      (DistribSMul.toAddMonoidHom (Pic0 ℂ F) σ⁻¹)).baseChange k - 1).ker) ≤
      TauCeti.genus ℂ F + 1 := by
  have hF : IsFunctionField ℂ F := hfg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let φ := AlgHom.id ℂ F
  let ψ := σ.toAlgHom
  have hφ : φ.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ Function.surjective_id
  have hψ : ψ.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ σ.surjective
  have hfinφ : FiniteAlong ℂ φ := finiteAlong_algEquiv (AlgEquiv.refl : F ≃ₐ[ℂ] F)
  have hfinψ : FiniteAlong ℂ ψ := finiteAlong_algEquiv σ
  have hsepφ := AlgebraicCurve.separableAlong_of_charZero φ hφ
  have hsepψ := AlgebraicCurve.separableAlong_of_charZero ψ hψ
  have hFI := AlgebraicCurve.fundamentalIdentityAlong φ hφ hfinφ hsepφ
  have hNφ := AlgebraicCurve.normFormulaAlong φ hfinφ hsepφ
  have hNψ := AlgebraicCurve.normFormulaAlong ψ hfinψ hsepψ
  have hC : Pic0.correspondence φ ψ hφ hψ hFI hfinψ hNψ =
      DistribSMul.toAddMonoidHom (Pic0 ℂ F) σ⁻¹ := by
    apply AddMonoidHom.ext
    intro x
    have hc := OggPort.nativePicardCorrespondence_postcompose
      φ φ σ hφ hφ (show (φ.comp σ.toAlgHom).toRingHom.IsIntegral from hψ) hFI
      hfinφ hNφ (show FiniteAlong ℂ (φ.comp σ.toAlgHom) from hfinψ) hNψ x
    change Pic0.correspondence φ ψ hφ hψ hFI hfinψ hNψ x =
      σ⁻¹ • Pic0.correspondence φ φ hφ hφ hFI hfinφ hNφ x at hc
    change _ = σ⁻¹ • x
    rw [hc]
    congr 1
    obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
    rw [Pic0.correspondence_mk]
    apply congrArg Pic0.mk
    apply Subtype.ext
    rw [Pic0.coe_degZeroCorrespondence, AlgebraicCurve.Divisor.correspondence_apply]
    exact AlgebraicCurve.Divisor.pushforwardAlong_pullbackAlong_of_surjective
      φ hφ Function.surjective_id _
  have hrank := finrank_ker_tate_correspondence_eq_twice F F hfg φ ψ hφ hψ hFI hfinψ hNψ p k
  rw [hC] at hrank
  rw [hrank]
  let R := AlgebraicCurve.regularDifferentials ℂ F
  let d := regularDifferentialCorrespondence F F hfg φ ψ hφ hψ hfinψ
  let U := (d - 1).ker.map R.subtype
  have hUdim : Module.finrank ℂ ((d - 1).ker) = Module.finrank ℂ U :=
    (Submodule.equivMapOfInjective R.subtype Subtype.val_injective _).finrank_eq
  rw [hUdim]
  by_contra! hlarge
  apply hσ
  refine algEquiv_eq_one_of_fixed_nativeRegularDifferentials hF hg σ U ?_ hlarge ?_
  · rintro w ⟨x, _, rfl⟩
    exact x.2
  · rintro w ⟨x, hx, rfl⟩
    have hdx : d x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    change AlgebraicCurve.Differential.pullbackAlong ψ (x : Ω[F⁄ℂ]) = (x : Ω[F⁄ℂ])
    have hv := congrArg Subtype.val hdx
    change AlgebraicCurve.Differential.traceAlong (AlgHom.id ℂ F)
      (AlgebraicCurve.Differential.pullbackAlong ψ (x : Ω[F⁄ℂ])) = (x : Ω[F⁄ℂ]) at hv
    rwa [traceAlong_id_apply] at hv

end NativeTate

end Paper60

#print axioms Paper60.finrank_fixed_regularDifferentials_le_quotientGenus
#print axioms Paper60.algEquiv_eq_one_of_fixed_regularDifferentials

#print axioms Paper60.algEquiv_eq_one_of_fixed_regularKaehlerDifferentials

#print axioms Paper60.algEquiv_eq_one_of_fixed_nativeRegularDifferentials

#print axioms Paper60.finrank_fixed_nativeJacobianTate_le
