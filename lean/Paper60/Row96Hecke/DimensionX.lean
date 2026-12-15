import Paper60.Row96Hecke.FormsModular
import Paper60.Row40.Poles
import Paper60.NearHurwitzWork.Level96
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # dim S₂(Γ_Δ(96)) ≤ 17

Port of `Row40Hecke/DimensionX` to the genus-17 curve X of Table 1, row 37. Every cusp stabilizer
of Γ₀(96) lies in Γ_Δ(96) (`NearHurwitzWork.L96.cusp_stabilizer_le`), so the cusp widths are those
of Γ₀(96). The denominator `η₄η₈η₁₂η₂₄` has order exactly two at all sixteen cusps of X₀(96), so
the ratios of weight-two cusp forms have at most simple poles at the 32 cusps of X. The divisor
has degree 32 = 2·17 − 2, and Clifford's theorem bounds its Riemann–Roch space by 17. -/

namespace Paper60.Row96Hecke.DimX

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane CongruenceSubgroup Filter
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The genus-17 curve. -/
abbrev XX := Analytic.Curve (gammaDelta 96 Da)

/-- The denominator: the plus form `η₄η₈η₁₂η₂₄`, of order exactly two at every cusp. -/
noncomputable def denomX : SX := plusPiece 3

theorem denomX_ne_zero (z : ℍ) : denomX z ≠ 0 := plusPiece_ne_zero 3 z

theorem denomX_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 96 s : ℝ) ((denomX : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (↑(if (96 : ℕ).gcd (s 1 0).natAbs ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96} : Finset ℕ) then 2 else 1 : ℕ) : ℕ∞) := by
  apply TauCeti.ModularForm.etaQuotient_slash_qExpansion_order 96 (plusExponent 3) (plus_weight 3) s
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 96,
      ((96 / (96 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 96 (plusExponent 3) ((96 : ℕ).gcd a.val) =
      if (96 : ℕ).gcd a.val ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96} : Finset ℕ) then 2 else 1 := by decide +kernel
  have hg : (96 : ℕ).gcd c = (96 : ℕ).gcd (c % 96) := by
    exact (Nat.gcd_rec 96 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (96 : ℕ).gcd (c ^ 2) = (96 : ℕ).gcd ((c % 96) ^ 2) := by
    rw [Nat.gcd_rec 96 (c ^ 2), Nat.gcd_rec 96 ((c % 96) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((96 / (96 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 96 (plusExponent 3) ((96 : ℕ).gcd c) =
      ((if (96 : ℕ).gcd c ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96} : Finset ℕ) then 2 else 1 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact check ⟨c % 96, Nat.mod_lt _ (by decide)⟩


/-- The ratio of a weight-two cusp form to the denominator on the genus-17 curve. -/
noncomputable def ratio (f : SX) :
    MeromorphicFunction XX :=
  Analytic.ratioOnCurve f denomX denomX_ne_zero

@[simp]
theorem ratio_apply_ofQuotient (f : SX) (τ : ℍ) :
    ratio f (ofQuotient (Quotient.mk _ τ)) =
      ((f τ / denomX τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ denomX_ne_zero τ

@[simp]
theorem ratio_finitePart_ofQuotient (f : SX) (τ : ℍ) :
    (ratio f).finitePart (ofQuotient (Quotient.mk _ τ)) =
      f τ / denomX τ :=
  MeromorphicFunction.finitePart_of_eq_coe (ratio_apply_ofQuotient f τ)

private theorem ext_ratioOnInterior
    {F G : MeromorphicFunction XX}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- Dividing cusp forms by the second eta product is an injective linear map
into the meromorphic function field of the actual compact curve. -/
noncomputable def ratioLinear : SX →ₗ[ℂ]
    MeromorphicFunction XX where
  toFun := ratio
  map_add' f g := by
    apply ext_ratioOnInterior
    intro τ
    rw [MeromorphicFunction.add_apply_of_eq_coe (ratio_apply_ofQuotient f τ)
      (ratio_apply_ofQuotient g τ), ratio_apply_ofQuotient]
    rw [add_apply, add_div]
  map_smul' c f := by
    apply ext_ratioOnInterior
    intro τ
    rw [Algebra.smul_def]
    simp only [RingHom.id_apply]
    rw [MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap c) _) (ratio_apply_ofQuotient f τ),
      ratio_apply_ofQuotient]
    simp [mul_div_assoc]

theorem ratioLinear_injective : Function.Injective ratioLinear := by
  intro f g he
  ext τ
  have H := congrArg (fun F : MeromorphicFunction XX =>
    F.finitePart (ofQuotient (Quotient.mk _ τ))) he
  change (ratio f).finitePart _ = (ratio g).finitePart _ at H
  rw [ratio_finitePart_ofQuotient, ratio_finitePart_ofQuotient] at H
  exact (div_left_inj₀ (denomX_ne_zero τ)).mp H






private abbrev H := gammaDelta 96 Da
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 96)
theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 96 Da)

private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = cuspWidthGamma0 96 s := by
  let E := cuspDatumGamma0 96 s
  have he : D.scaling = E.scaling := hD
  have hi : Subgroup.CuspDatum.widthIndex coverLe D E he = 1 := by
    rw [Subgroup.CuspDatum.widthIndex_eq_relIndex, _root_.Subgroup.relIndex_eq_one]
    exact NearHurwitzWork.L96.cusp_stabilizer_le s
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  simpa only [hi, Nat.cast_one, one_mul, E, cuspDatumGamma0_width] using hw

theorem cuspPeriod (f : SX) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (cuspWidthGamma0 96 s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := cuspWidthGamma0 96 s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      simpa only [coe_cuspGeneratorGamma0, zpow_natCast] using NearHurwitzWork.L96.cuspGenerator_mem s
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : SX) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : SX) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (cuspWidthGamma0 96 s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast cuspWidthGamma0_pos 96 s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : SX) (s : SL(2, ℤ)) :
    cuspFunction (cuspWidthGamma0 96 s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast cuspWidthGamma0_pos 96 s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- At the cusp represented by a normalized integral scaling, the ratio has order
at least one minus the denomXinator's Fourier order. -/
private theorem ratio_order_at_cusp (f : SX) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (cuspWidthGamma0 96 s : ℝ) (slashed denomX s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (ratio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := cuspWidthGamma0 96 s
  let F := cuspFunction w (slashed f s)
  let G := cuspFunction w (slashed denomX s)
  have he : (fun τ : ℍ ↦ f (sl2zToPSL2R s • τ) / denomX (sl2zToPSL2R s • τ)) =
      slashed f s / slashed denomX s := by
    simp_rw [UpperHalfPlane.sl2zToPSL2R_smul]
    simpa [slashed, TauCeti.ModularForm.SL_slash_zero] using
      (_root_.ModularForm.div_slash_SL2 2 2 s (f : ℍ → ℂ) (denomX : ℍ → ℂ))
  rw [he]
  have hgerm : cuspFunction w (slashed f s / slashed denomX s) =ᶠ[nhdsWithin 0 {0}ᶜ] F / G :=
    TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· / ·) (slashed f s) (slashed denomX s)
  rw [_root_.meromorphicOrderAt_congr hgerm]
  change _ ≤ _root_.meromorphicOrderAt (F / G) 0
  have hF : AnalyticAt ℂ F 0 := analytic_slashed f s
  have hG : AnalyticAt ℂ G 0 := analytic_slashed denomX s
  have hGn : _root_.meromorphicOrderAt G 0 = n := by
    rw [hG.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hG, hn]
    rfl
  have hFp : 0 < _root_.meromorphicOrderAt F 0 :=
    (hF.meromorphicOrderAt_pos_iff_eq_zero).mpr (slashed_cuspFunction_zero f s)
  rw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, hGn]
  by_cases htop : _root_.meromorphicOrderAt F 0 = ⊤
  · simp [htop]
  lift _root_.meromorphicOrderAt F 0 to ℤ using htop with m hm
  change (↑((1 : ℤ) - (n : ℤ)) : WithTop ℤ) ≤ ↑(m - (n : ℤ))
  have hm' : (0 : ℤ) < m := by exact_mod_cast hFp
  exact_mod_cast (show (1 : ℤ) - n ≤ m - n by omega)

def etaDenominatorOrder (c : ℤ) : ℕ :=
  if (96 : ℕ).gcd c.natAbs ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96} : Finset ℕ) then 2 else 1

/-- At every cusp the pole order is at most the order of the denomXinator minus one. -/
theorem ratio_order_cuspOrbitOfSL2Z (f : SX) (s : SL(2, ℤ)) :
    ((1 - (etaDenominatorOrder (s 1 0) : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (ratio f) := by
  obtain ⟨C, hc, hC⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
    (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
  have he : C.cuspOrbit = H.cuspOrbitOfSL2Z s := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]
  rw [← he]
  exact ratio_order_at_cusp f s C hC _ (denomX_order s)






private abbrev poleDenominators : Finset ℕ := {1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96}

private abbrev poleBaseCusps : Type :=
  {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 96 C).1 : ℕ) ∈ poleDenominators}

/-- The upstairs cusps where the eta-form ratios can have poles. -/
abbrev poleCusps : Type :=
  {C : Γ.CuspOrbit // ((gamma0CuspOrbitEquiv 96 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ poleDenominators}

private theorem poleBaseCusps_card : Nat.card poleBaseCusps = 16 := by
  let B := {g : (96 : ℕ).divisors // (g.val : ℕ) ∈ poleDenominators}
  let T (g : (96 : ℕ).divisors) := (ZMod (Nat.gcd g.val (96 / g.val)))ˣ
  let E : poleBaseCusps ≃ Σ g : B, T g.val :=
    (Equiv.subtypeEquiv (gamma0CuspOrbitEquiv 96) (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv T (fun g => g.val ∈ poleDenominators))
  have chk : (∑ g : B, Nat.totient (Nat.gcd g.val.val (96 / g.val.val))) = 16 := by decide +kernel
  rw [Nat.card_congr E, Nat.card_sigma, ← chk]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : NeZero (Nat.gcd g.val.val (96 / g.val.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.val.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem cuspFiber_card (C : Γ₀.CuspOrbit) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 2 := by
  exact NearHurwitzWork.L96.cuspFiber_card C

private instance : Finite poleBaseCusps := by
  unfold poleBaseCusps
  infer_instance

private instance : Finite poleCusps := by
  unfold poleCusps
  infer_instance

theorem poleCusps_card : Nat.card poleCusps = 32 := by
  let E : (Σ C : poleBaseCusps, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃
      poleCusps := Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  let : Fintype poleBaseCusps := Fintype.ofFinite _
  rw [Nat.card_congr E.symm, Nat.card_sigma]
  simp_rw [cuspFiber_card]
  have hC : Fintype.card poleBaseCusps = 16 := by rw [← Nat.card_eq_fintype_card, poleBaseCusps_card]
  simp [hC]

private instance : Fintype poleCusps := Fintype.ofFinite _

/-- The finite set of points of the actual curve with possible poles. -/
def polePoints : Finset XX := by
  classical
  exact Finset.univ.image (fun C : poleCusps => ofCusp C.val)

theorem polePoints_card : polePoints.card = 32 := by
  classical
  unfold polePoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, poleCusps_card]

local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The sum of the eight possible poles, as a divisor on the places. -/
def poles : Divisor ℂ (MeromorphicFunction XX) :=
  ∑ P ∈ polePoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint P

theorem poles_degree : Divisor.degree poles = 32 := by
  classical
  simp [poles, map_sum, Finset.sum_map, polePoints_card]

private theorem poles_coeff (x : XX) [Decidable (x ∈ polePoints)] :
    poles.coeff (MeromorphicFunction.place x) = if x ∈ polePoints then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ polePoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ polePoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [poles, WeilDivisor.coeff_sum_ofPoint, hm]

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split <;> decide

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 96).cuspOrbitOfSL2Z s := by
  apply Subtype.ext
  rfl

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : SX) (x : XX) :
    ((-poles.coeff (MeromorphicFunction.place x) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order x (ratio f) := by
  classical
  have hnonpos (y : XX) :
      ((-poles.coeff (MeromorphicFunction.place y) : ℤ) : WithTop ℤ) ≤ 0 := by
    exact_mod_cast neg_nonpos.mpr (WeilDivisor.coeff_nonneg poles_nonneg _)
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h τ =>
      exact le_trans (hnonpos _) (MeromorphicFunction.order_nonneg_iff.mpr (by simp))
  | ofCusp C =>
    obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    have ho := ratio_order_cuspOrbitOfSL2Z f s
    by_cases h : (96 : ℕ).gcd (s 1 0).natAbs ∈ poleDenominators
    · have hbad : ((gamma0CuspOrbitEquiv 96
          (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ poleDenominators := by
        simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
      have hm : ofCusp (H.cuspOrbitOfSL2Z s) ∈ polePoints := by
        exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩
      rw [poles_coeff, ite_eq_left hm]
      simpa [etaDenominatorOrder, h] using ho
    · exact le_trans (hnonpos _) (by simpa [etaDenominatorOrder, h] using ho)

/-- Dividing any weight-two cusp form by the second eta quotient gives a
function in the Riemann–Roch space of the same degree-eight divisor. -/
theorem ratio_mem (f : SX) : ratio f ∈ riemannRochSpace poles := by
  by_cases hf : ratio f = 0
  · rw [hf]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hf).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change -poles.coeff (MeromorphicFunction.place x) ≤ (MeromorphicFunction.place x).ord (ratio f)
  rw [← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hf]
  exact ratio_order_ge f x



/-- **dim S₂(Γ_Δ(96)) ≤ 17.** -/
theorem finrank_SX_le : Module.finrank ℂ SX ≤ 17 := by
  have hL := MeromorphicFunction.isFunctionField (X := XX)
  have hex : IsIntegrallyClosedIn ℂ (MeromorphicFunction XX) := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL poles
  have hg : genus ℂ (MeromorphicFunction XX) = 17 := NearHurwitzWork.L96.k96_genus
  have hcl := Divisor.two_mul_dim_le_degree_add_two hL hex (D := poles) (by rw [poles_degree]; norm_num)
    (by rw [poles_degree, hg]; norm_num)
  rw [poles_degree, Divisor.dim_def] at hcl
  let r : SX →ₗ[ℂ] riemannRochSpace poles := ratioLinear.codRestrict _ ratio_mem
  have hr : Function.Injective r := fun f g h ↦ ratioLinear_injective (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hr
  omega


/-- S₂(Γ_Δ(96)) is finite-dimensional: it injects into a Riemann–Roch space. -/
theorem finiteDimensional_SX : FiniteDimensional ℂ SX := by
  have := finiteDimensional_riemannRochSpace (MeromorphicFunction.isFunctionField (X := XX)) poles
  let r : SX →ₗ[ℂ] riemannRochSpace poles := ratioLinear.codRestrict _ ratio_mem
  exact FiniteDimensional.of_injective r fun f g h ↦ ratioLinear_injective (congrArg Subtype.val h)

end
end Paper60.Row96Hecke.DimX
