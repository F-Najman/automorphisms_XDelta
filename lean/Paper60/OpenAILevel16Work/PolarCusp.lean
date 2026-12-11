import Paper60.CuspOrder
import Paper60.OpenAILevel16Work.Model
import Paper60.X13ModelWork.DegreeAndGeneration.Result
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation

open CongruenceSubgroup Filter Matrix MulAction OnePoint Subgroup
open ProjectiveSpecialLinearGroup Subgroup.CompactifiedQuotient TauCeti
open TauCeti.RiemannSurface Topology UpperHalfPlane
open Paper60.IndependentWork.X13Hyperelliptic Paper60.X13ModelWork.CompactDescent
open scoped MatrixGroups Manifold IntermediateField

noncomputable section

namespace Paper60.OpenAILevel16Work.Model

/-- The polar cusp is represented by 3/8. -/
private def polarMatrix : SL(2, ℤ) := ⟨!![3, 1; 8, 3], by decide⟩

private theorem polarMatrix_conj_T (j : ℤ) :
    polarMatrix * ModularGroup.T ^ j * polarMatrix⁻¹ ∈ Gamma1 16 ↔ 2 ∣ j := by
  rw [mem_Gamma1_iff_dvd_lowerRow, polarMatrix.coe_conj_T_zpow j]
  change ((16 : ℤ) ∣ -j * 8 ^ 2) ∧ ((16 : ℤ) ∣ 1 + j * 3 * 8 - 1) ↔ _
  norm_num
  omega

private theorem polarMatrix_neg_conj_T (j : ℤ) :
    -(polarMatrix * ModularGroup.T ^ j * polarMatrix⁻¹) ∉ Gamma1 16 := by
  rw [mem_Gamma1_iff_dvd_lowerRow]
  intro h
  have hd := h.2
  rw [Matrix.SpecialLinearGroup.coe_neg, polarMatrix.coe_conj_T_zpow j] at hd
  change (16 : ℤ) ∣ -(1 + j * 3 * 8) - 1 at hd
  omega

private abbrev Γ := (Gamma1 16).map sl2zToPSL2R

private def polarGenerator : Γ :=
  ⟨sl2zToPSL2R (polarMatrix * ModularGroup.T ^ (2 : ℤ) * polarMatrix⁻¹),
    mem_map_of_mem _ ((polarMatrix_conj_T 2).2 dvd_rfl)⟩

private theorem polarGenerator_coe :
    (polarGenerator : PSL(2, ℝ)) =
      sl2zToPSL2R polarMatrix * upperRightHom 2 * (sl2zToPSL2R polarMatrix)⁻¹ := by
  change sl2zToPSL2R (_ * _ * _) = _
  rw [map_mul, map_mul, map_inv, sl2zToPSL2R_T_zpow]
  norm_num

private def polarDatum : Γ.CuspDatum where
  cusp := sl2zToPSL2R polarMatrix • ∞
  scaling := (sl2zToPSL2R polarMatrix)⁻¹
  generator := polarGenerator
  width := 2
  width_pos := by norm_num
  scaling_mul_generator_mul_inv := by
    rw [polarGenerator_coe, inv_inv]
    simp [mul_assoc]
  zpowers_generator := by
    refine le_antisymm ?_ ?_
    · rw [zpowers_le, mem_stabilizer_iff, Subgroup.smul_def, polarGenerator_coe,
        mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul_infty]
    · rintro ⟨_, a, ha, rfl⟩ hg
      have hc : (polarMatrix⁻¹ * a * polarMatrix) 1 0 = 0 := by
        rw [← sl2zToPSL2R_smul_infty_eq_infty_iff, map_mul, map_mul, map_inv, mul_smul, mul_smul,
          inv_smul_eq_iff]
        exact mem_stabilizer_iff.mp hg
      obtain ⟨j, hj⟩ : ∃ j : ℤ, polarMatrix⁻¹ * a * polarMatrix = ModularGroup.T ^ j ∨
          polarMatrix⁻¹ * a * polarMatrix = -ModularGroup.T ^ j := by
        rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
        exacts [⟨_, Or.inl h⟩, ⟨_, Or.inr h⟩]
      have hconj : a = polarMatrix * (polarMatrix⁻¹ * a * polarMatrix) * polarMatrix⁻¹ := by group
      rcases hj with hj | hj
      · rw [hj] at hconj
        obtain ⟨k, hk⟩ := (polarMatrix_conj_T j).1 (hconj ▸ ha)
        refine mem_zpowers_iff.mpr ⟨k, Subtype.ext ?_⟩
        change ((polarGenerator : PSL(2, ℝ)) ^ k) = sl2zToPSL2R a
        rw [hconj, hk, _root_.zpow_mul, ← conj_zpow, map_zpow]
        rfl
      · rw [hj, mul_neg, neg_mul] at hconj
        exact (polarMatrix_neg_conj_T j (hconj ▸ ha)).elim

/-- The cusp at which the two model coordinates have poles. -/
def polarCusp : X16 := ofCusp ((Gamma1 16).cuspOrbitOfSL2Z polarMatrix)

private theorem polarCusp_eq : polarCusp = ofCusp polarDatum.cuspOrbit := by
  apply congrArg ofCusp
  apply Subtype.ext
  rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val]
  rfl

private theorem polarGrowth (e : Fin 8 → ℤ) (c : ℂ) (hc : c ≠ 0) (m : ℝ)
    (hs : ∑ i : Fin 8, (e i : ℝ) *
      bernoulliFun 2 (((idx16 i * 6 % 16 : ℤ) : ℝ) / 16) = -(m / 4)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto
      (fun τ : ℍ ↦ ‖c * etaProd 16 Finset.univ idx16 e (polarDatum.scaling⁻¹ • τ)‖ /
        ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ (-(m / 2))) atImInfty (𝓝 L) := by
  obtain ⟨δ, s, hδ, hscale⟩ := Genus18_PolarScaleFactors16 polarMatrix (by decide)
  have hδ6 : δ 0 0 = 6 := hδ
  obtain ⟨C, hC, hlim⟩ := PoleDivisor_PoleDivisor_SiegelProductPositiveLeadingNorm16 e δ
  rw [hδ6, hs] at hlim
  have hlim := hlim.comp (tendsto_aff ((8 : ℝ) / 2) ((s : ℝ) / 2) (by norm_num))
  refine ⟨‖c‖ * C, mul_pos (norm_pos_iff.mpr hc) hC, (hlim.const_mul ‖c‖).congr fun τ ↦ ?_⟩
  have hsmul : polarDatum.scaling⁻¹ • τ = polarMatrix • τ := by
    change ((sl2zToPSL2R polarMatrix)⁻¹)⁻¹ • τ = _
    rw [inv_inv, sl2zToPSL2R_smul]
  simp only [Function.comp_apply, aff_im, hsmul, etaProd, hscale, norm_mul,
    TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg, coe_im]
  rw [← mul_assoc]
  congr 2
  ring

private theorem polarOrder {f : F16curve} {h : ℍ → ℂ} (hf : Extends16 f h) (m : ℤ)
    {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun τ : ℍ ↦ ‖h (polarDatum.scaling⁻¹ • τ)‖ /
      ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ (-((m : ℝ) / 2)))
      atImInfty (𝓝 L)) :
    MeromorphicFunction.order polarCusp f = ((-m : ℤ) : WithTop ℤ) := by
  have hf₀ : f ≠ 0 := by
    intro hz
    subst f
    have hh (τ : ℍ) : h τ = 0 := by symm; exact OnePoint.coe_injective (by simpa using hf τ)
    simp only [hh, norm_zero, zero_div] at hlim
    exact hL.ne' (tendsto_nhds_unique hlim tendsto_const_nhds)
  rw [polarCusp_eq]
  obtain ⟨k, hk, hval⟩ := order_ofCusp_eq_of_tendsto_norm_div_rpow polarDatum hf₀
    (Filter.Eventually.of_forall fun τ ↦ hf (polarDatum.scaling⁻¹ • τ)) hL.ne' hlim
  rw [hk]
  change (k : ℝ) = 2 * (-((m : ℝ) / 2)) at hval
  have hki : k = -m := by exact_mod_cast (show (k : ℝ) = -(m : ℝ) by linarith)
  rw [hki]

theorem x_order_polarCusp {f : F16curve} (hf : Extends16 f x16) :
    MeromorphicFunction.order polarCusp f = (-2 : WithTop ℤ) := by
  have hs := (AnalyticEquation_PolarBernoulliSums16 3 (by decide)).1
  obtain ⟨L, hL, hlim⟩ := polarGrowth mx (-1) (by norm_num) 2 (by norm_num at hs ⊢; exact hs)
  simpa using polarOrder hf 2 hL (by simpa [x16] using hlim)

theorem y_order_polarCusp {f : F16curve} (hf : Extends16 f y16) :
    MeromorphicFunction.order polarCusp f = (-5 : WithTop ℤ) := by
  have hs := (AnalyticEquation_PolarBernoulliSums16 3 (by decide)).2
  obtain ⟨L, hL, hlim⟩ := polarGrowth my 2 (by norm_num) 5 (by norm_num at hs ⊢; exact hs)
  simpa using polarOrder hf 5 hL (by simpa [y16] using hlim)

/-- The descended coordinate x has a single double pole. -/
theorem x_total_pole_order {f : F16curve} (hf : Extends16 f x16) :
    ∑ᶠ P : X16, (-(MeromorphicFunction.order P f).untopD 0).toNat = 2 := by
  exact PoleDivisor_PoleDivisor_XOfPolarRepresentativeOrder16 hf XHolomorphic XInvariant
    polarMatrix (by decide) (by decide) (x_order_polarCusp hf)

theorem x_order_nonneg_away_from_polarCusp {f : F16curve} (hf : Extends16 f x16)
    {P : X16} (hP : P ≠ polarCusp) : 0 ≤ MeromorphicFunction.order P f := by
  cases P with
  | ofQuotient p => exact DegreeTwo_DegreeTwo_CompactXOrderNonnegOnOpen16 hf p
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (Gamma1 16).cuspOrbitOfSL2Z_surjective C
    apply Genus16_CompactXOrdersAtRepresentedCusps16 polarMatrix hf XHolomorphic XInvariant
      (by decide) (by decide) γ
    intro he
    exact hP (congrArg ofCusp he)

theorem x_polarCusp_eq_infty {f : F16curve} (hf : Extends16 f x16) :
    f polarCusp = ∞ := by
  apply MeromorphicFunction.order_neg_iff.mp
  rw [x_order_polarCusp hf]
  decide

/-- The descended coordinate x defines a degree-two map to the Riemann sphere. -/
theorem x_map_degree {f : F16curve} (hf : Extends16 f x16) :
    let : CompactSpace X16 := DegreeTwo_DegreeTwo_CompactSpace16
    degree (FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable
      (DegreeTwo_NonconstantOfExtendsAtPole16 hf (x_polarCusp_eq_infty hf))) = 2 := by
  let _ : CompactSpace X16 := DegreeTwo_DegreeTwo_CompactSpace16
  exact DegreeTwo_DegreeTwo_MapDegreeOfSingleDoublePole16 hf (x_polarCusp_eq_infty hf)
    (x_order_polarCusp hf)
    (fun P hP ↦ MeromorphicFunction.order_nonneg_iff.mp (x_order_nonneg_away_from_polarCusp hf hP))

private def xMap {f : F16curve} (hf : Extends16 f x16) :
    FiniteHolomorphicMap X16 (OnePoint ℂ) := by
  let _ : CompactSpace X16 := DegreeTwo_DegreeTwo_CompactSpace16
  exact FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable
    (DegreeTwo_NonconstantOfExtendsAtPole16 hf (x_polarCusp_eq_infty hf))

private def xPullback {f : F16curve} (hf : Extends16 f x16) : RatFunc ℂ →ₐ[ℂ] F16curve :=
  (MeromorphicFunction.comapₐ (xMap hf) (xMap hf).holomorphic (xMap hf).nonconstant).comp
    MeromorphicFunction.ratFuncEquiv.toAlgHom

open X13ModelWork.SexticExtension in
private theorem xPullback_eq {f : F16curve} (hf : Extends16 f x16)
    (ht : Transcendental ℂ f) : xPullback hf = ratFuncEmb f ht := by
  refine X13ModelWork.DegreeAndGeneration.ratFunc_algHom_ext ?_
  rw [ratFuncEmb_X]
  apply MeromorphicFunction.ext
  intro P
  simp [xPullback, MeromorphicFunction.ratFuncEquiv_X, xMap]

/-- The degree-two coordinate is transcendental over the complex constants. -/
theorem x_transcendental {f : F16curve} (hf : Extends16 f x16) :
    Transcendental ℂ f := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  rintro ⟨c, rfl⟩
  exact OnePoint.coe_ne_infty c (by simpa using x_polarCusp_eq_infty hf)


/-- The extension of the meromorphic function field over the x-coordinate has degree two. -/
theorem x_function_field_degree {f : F16curve} (hf : Extends16 f x16) :
    Module.finrank ℂ⟮f⟯ F16curve = 2 := by
  let _ : CompactSpace X16 := DegreeTwo_DegreeTwo_CompactSpace16
  have ht := x_transcendental hf
  let e := RatFunc.algEquivOfTranscendental f ht
  let _ : Algebra (RatFunc ℂ) F16curve := (xPullback hf).toRingHom.toAlgebra
  let _ : Algebra (RatFunc ℂ) ℂ⟮f⟯ := e.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc ℂ) ℂ⟮f⟯ F16curve :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      congrArg (fun φ : RatFunc ℂ →ₐ[ℂ] F16curve ↦ φ r) (xPullback_eq hf ht)
  have he : Module.finrank (RatFunc ℂ) ℂ⟮f⟯ = 1 :=
    Module.finrank_of_bijective_algebraMap e.bijective
  have hdeg := MeromorphicFunction.finrank_ratFunc_eq_degree (xMap hf) rfl
  change Module.finrank (RatFunc ℂ) F16curve = _ at hdeg
  rw [← Module.finrank_mul_finrank (RatFunc ℂ) ℂ⟮f⟯ F16curve, he, one_mul] at hdeg
  exact hdeg.trans (x_map_degree hf)

/-- The odd pole order of y excludes membership in the field generated by x. -/
theorem y_notMem_x_field {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16) :
    g ∉ ℂ⟮f⟯ := by
  intro h
  have ht := x_transcendental hf
  obtain ⟨r, hr⟩ := (X13ModelWork.SexticExtension.mem_range_ratFuncEmb_iff ht g).2 h
  rw [← xPullback_eq hf ht] at hr
  have hm := DegreeTwo_LocalMultiplicityOfDoublePole16 hf (x_polarCusp_eq_infty hf)
    (x_order_polarCusp hf)
  have horder := MeromorphicFunction.meromorphicOrderAt_finitePart_comap
    (φ := xMap hf) (xMap hf).holomorphic (xMap hf).nonconstant
    (MeromorphicFunction.ratFuncEquiv r) polarCusp
  simp only [← MeromorphicFunction.order_apply] at horder
  change MeromorphicFunction.order polarCusp (xPullback hf r) = _ at horder
  change localMultiplicity (xMap hf) polarCusp = 2 at hm
  rw [hr, y_order_polarCusp hg, hm] at horder
  generalize ho : MeromorphicFunction.order ((xMap hf) polarCusp)
    (MeromorphicFunction.ratFuncEquiv r) = o at horder
  cases o using WithTop.recTopCoe with
  | top => simp at horder
  | coe k =>
    change ((-5 : ℤ) : WithTop ℤ) = (k : WithTop ℤ) * ((2 : ℤ) : WithTop ℤ) at horder
    rw [← WithTop.coe_mul] at horder
    have hz : (-5 : ℤ) = k * 2 := WithTop.coe_injective horder
    omega

/-- The two descended coordinates generate the meromorphic function field of X₁(16). -/
theorem coordinates_generate_field {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16) :
    ℂ⟮f, g⟯ = ⊤ := by
  let K := ℂ⟮f⟯
  have hdeg := x_function_field_degree hf
  have hprime : Nat.Prime (Module.finrank K F16curve) := by
    change Nat.Prime (Module.finrank ℂ⟮f⟯ F16curve)
    rw [hdeg]
    decide
  let _ := IntermediateField.isSimpleOrder_of_finrank_prime K F16curve hprime
  have hgen : K⟮g⟯ = ⊤ := by
    rcases eq_bot_or_eq_top (K⟮g⟯) with hbot | htop
    · have hmem : g ∈ (⊥ : IntermediateField K F16curve) :=
        hbot ▸ IntermediateField.mem_adjoin_simple_self K g
      exfalso
      apply y_notMem_x_field hf hg
      obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hmem
      exact k.property
    · exact htop
  change ℂ⟮f⟯⟮g⟯ = ⊤ at hgen
  rw [← IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]

end Paper60.OpenAILevel16Work.Model
