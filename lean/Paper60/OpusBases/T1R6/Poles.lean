import Paper60.OpusBases.T1R6.Cusp
import Paper60.Level63CuspRatios
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Fiber
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import Paper60.Level63FiniteAutomorphisms

/-! # Table 1 row 6: a divisor of degree six bounding the poles of the ratios on `X_Δ(28)`

The denominator `x₁ = η(2τ)η(4τ)η(14τ)η(28τ)` is a form on `Γ₀(28)`. At a cusp of `X₀(28)` with
denominator `d` its order is `1, 1, 2, 1, 1, 2` for `d = 1, 2, 4, 7, 14, 28` (Ligozat). The
covering `X_Δ(28) → X₀(28)` is unramified (the stabilizer of every cusp in `Γ₀(28)` lies in
`Γ_Δ(28)`, `NearHurwitzWork.L28.cusp_stabilizer_le`), so the widths agree and `x₁` has order two
exactly at the `2 · 3 = 6` cusps of `X_Δ(28)` over the two cusps with `d ∈ {4, 28}`, and order one
at the other twelve. Dividing a weight-two cusp form by `x₁` therefore gives a function in `L(D)`,
`D` the sum of those six cusps, of degree `6 = 2g − 2`.
-/

namespace Paper60.OpusBases.T1R6

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane CongruenceSubgroup
open Filter TauCeti.ModularForm
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The compact curve `X_Δ(28)`, `Δ = {±1, ±13}` (Table 1 row 6). -/
abbrev Y := Analytic.Curve H
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 28)

theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono NearHurwitzWork.L28.H_le

/-! ### Ratios -/

/-- The denominator `x₁ = η₂η₄η₁₄η₂₈`. -/
def denom : CuspForm HG 2 := cusp 1

theorem denom_ne_zero (τ : ℍ) : denom τ ≠ 0 := cusp_ne_zero 1 τ

/-- The ratio of a weight-two cusp form to `x₁` on the compact curve. -/
def ratio (f : CuspForm HG 2) : MeromorphicFunction Y :=
  Analytic.ratioOnCurve f denom denom_ne_zero

@[simp]
theorem ratio_apply_ofQuotient (f : CuspForm HG 2) (τ : ℍ) :
    ratio f (ofQuotient (Quotient.mk _ τ)) = ((f τ / denom τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ denom_ne_zero τ

@[simp]
theorem ratio_finitePart_ofQuotient (f : CuspForm HG 2) (τ : ℍ) :
    (ratio f).finitePart (ofQuotient (Quotient.mk _ τ)) = f τ / denom τ :=
  MeromorphicFunction.finitePart_of_eq_coe (ratio_apply_ofQuotient f τ)

private theorem ext_ratioOnInterior {F G : MeromorphicFunction Y}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- Division by `x₁` as a linear map into the meromorphic function field. -/
def ratioLinear : CuspForm HG 2 →ₗ[ℂ] MeromorphicFunction Y where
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
  have H := congrArg (fun F : MeromorphicFunction Y =>
    F.finitePart (ofQuotient (Quotient.mk _ τ))) he
  change (ratio f).finitePart _ = (ratio g).finitePart _ at H
  rw [ratio_finitePart_ofQuotient, ratio_finitePart_ofQuotient] at H
  exact (div_left_inj₀ (denom_ne_zero τ)).mp H

/-! ### Orders at the cusps -/

private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = cuspWidthGamma0 28 s := by
  let E := cuspDatumGamma0 28 s
  have he : D.scaling = E.scaling := hD
  have hi : Subgroup.CuspDatum.widthIndex coverLe D E he = 1 := by
    rw [Subgroup.CuspDatum.widthIndex_eq_relIndex, _root_.Subgroup.relIndex_eq_one]
    exact NearHurwitzWork.L28.cusp_stabilizer_le s
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  simpa only [hi, Nat.cast_one, one_mul, E, cuspDatumGamma0_width] using hw

theorem cuspPeriod (f : CuspForm HG 2) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (cuspWidthGamma0 28 s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := cuspWidthGamma0 28 s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      simpa only [coe_cuspGeneratorGamma0, zpow_natCast] using
        NearHurwitzWork.L28.cuspGenerator_mem s
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : CuspForm HG 2) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : CuspForm HG 2) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (cuspWidthGamma0 28 s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast cuspWidthGamma0_pos 28 s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : CuspForm HG 2) (s : SL(2, ℤ)) :
    cuspFunction (cuspWidthGamma0 28 s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast cuspWidthGamma0_pos 28 s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- The cusp denominators at which `x₁` has order two. -/
abbrev poleDenominators : Finset ℕ := {4, 28}

/-- The order of `x₁` at a cusp with the given denominator. -/
def layerCount (g : ℕ) : ℕ := if g ∈ poleDenominators then 2 else 1

/-- The order of `x₁` at the cusp `s ∞`, read from the lower-left entry of `s`. -/
def denomOrder (c : ℤ) : ℕ := layerCount ((28 : ℕ).gcd c.natAbs)

theorem denom_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 28 s : ℝ) ((denom : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (denomOrder (s 1 0) : ℕ∞) := by
  change (qExpansion (cuspWidthGamma0 28 s : ℝ)
    ((fun τ : ℍ ↦ etaQuotient 28 (etaExponent 1) τ) ∣[(2 : ℤ)] s)).order = _
  apply etaQuotient_slash_qExpansion_order 28 (etaExponent 1) (eta_weight 1) s
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 28,
      ((28 / (28 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        etaQuotientOrder 28 (etaExponent 1) ((28 : ℕ).gcd a.val) =
      (layerCount ((28 : ℕ).gcd a.val) : ℚ) := by
    decide +kernel
  have hg : (28 : ℕ).gcd c = (28 : ℕ).gcd (c % 28) := by
    exact (Nat.gcd_rec 28 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (28 : ℕ).gcd (c ^ 2) = (28 : ℕ).gcd ((c % 28) ^ 2) := by
    rw [Nat.gcd_rec 28 (c ^ 2), Nat.gcd_rec 28 ((c % 28) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← etaQuotientOrder_gcd]
  change ((28 / (28 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    etaQuotientOrder 28 (etaExponent 1) ((28 : ℕ).gcd c) = ((layerCount ((28 : ℕ).gcd c) : ℕ) : ℚ)
  rw [hg₂, hg]
  exact check ⟨c % 28, Nat.mod_lt _ (by decide)⟩

/-- At the cusp represented by a normalized integral scaling, the ratio has order at least one
minus the order of the denominator. -/
private theorem ratio_order_at_cusp (f : CuspForm HG 2) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (cuspWidthGamma0 28 s : ℝ) (slashed denom s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (ratio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := cuspWidthGamma0 28 s
  let F := cuspFunction w (slashed f s)
  let G' := cuspFunction w (slashed denom s)
  have he : (fun τ : ℍ ↦ f (sl2zToPSL2R s • τ) / denom (sl2zToPSL2R s • τ)) =
      slashed f s / slashed denom s := by
    simp_rw [UpperHalfPlane.sl2zToPSL2R_smul]
    simpa [slashed, TauCeti.ModularForm.SL_slash_zero] using
      (_root_.ModularForm.div_slash_SL2 2 2 s (f : ℍ → ℂ) (denom : ℍ → ℂ))
  rw [he]
  have hgerm : cuspFunction w (slashed f s / slashed denom s) =ᶠ[nhdsWithin 0 {0}ᶜ] F / G' :=
    TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· / ·) (slashed f s) (slashed denom s)
  rw [_root_.meromorphicOrderAt_congr hgerm]
  change _ ≤ _root_.meromorphicOrderAt (F / G') 0
  have hF : AnalyticAt ℂ F 0 := analytic_slashed f s
  have hG : AnalyticAt ℂ G' 0 := analytic_slashed denom s
  have hGn : _root_.meromorphicOrderAt G' 0 = n := by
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

/-- At every cusp the pole order is at most the order of the denominator minus one. -/
theorem ratio_order_cuspOrbitOfSL2Z (f : CuspForm HG 2) (s : SL(2, ℤ)) :
    ((1 - (denomOrder (s 1 0) : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (ratio f) := by
  obtain ⟨C, hc, hC⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
    (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
  have he : C.cuspOrbit = H.cuspOrbitOfSL2Z s := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]
  rw [← he]
  exact ratio_order_at_cusp f s C hC _ (denom_order s)

/-! ### The pole divisor -/

/-- The six cusps of `X_Δ(28)` over the cusps of `X₀(28)` with denominators 4 and 28. -/
abbrev poleCusps : Type :=
  {C : Γ.CuspOrbit //
    ((gamma0CuspOrbitEquiv 28 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ poleDenominators}

private abbrev poleBaseCusps : Type :=
  {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 28 C).1 : ℕ) ∈ poleDenominators}

private theorem poleBaseCusps_card : Nat.card poleBaseCusps = 2 := by
  let B := {g : (28 : ℕ).divisors // (g.val : ℕ) ∈ poleDenominators}
  let T (g : (28 : ℕ).divisors) := (ZMod (Nat.gcd g.val (28 / g.val)))ˣ
  let E : poleBaseCusps ≃ Σ g : B, T g.val :=
    (Equiv.subtypeEquiv (gamma0CuspOrbitEquiv 28) (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv T (fun g => g.val ∈ poleDenominators))
  have chk : (∑ g : B, Nat.totient (Nat.gcd g.val.val (28 / g.val.val))) = 2 := by decide +kernel
  rw [Nat.card_congr E, Nat.card_sigma, ← chk]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : NeZero (Nat.gcd g.val.val (28 / g.val.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.val.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Every cusp of `X₀(28)` has three preimages: the covering is unramified of degree three. -/
private theorem cuspFiber_card (C : Γ₀.CuspOrbit) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 3 :=
  NearHurwitzWork.L28.cuspFiber_card C

private instance : Finite poleBaseCusps := by
  unfold poleBaseCusps
  infer_instance

private instance : Finite poleCusps := by
  unfold poleCusps
  infer_instance

theorem poleCusps_card : Nat.card poleCusps = 6 := by
  let E : (Σ C : poleBaseCusps, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃
      poleCusps := Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  let : Fintype poleBaseCusps := Fintype.ofFinite _
  rw [Nat.card_congr E.symm, Nat.card_sigma]
  simp_rw [cuspFiber_card]
  have hC : Fintype.card poleBaseCusps = 2 := by rw [← Nat.card_eq_fintype_card, poleBaseCusps_card]
  simp [hC]

private instance : Fintype poleCusps := Fintype.ofFinite _

/-- The six cusps as points of the curve. -/
def polePoints : Finset Y := by
  classical
  exact Finset.univ.image (fun C : poleCusps => ofCusp C.val)

theorem polePoints_card : polePoints.card = 6 := by
  classical
  unfold polePoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, poleCusps_card]

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 28).cuspOrbitOfSL2Z s := by
  apply Subtype.ext
  rfl

theorem mem_polePoints (s : SL(2, ℤ)) :
    ofCusp (H.cuspOrbitOfSL2Z s) ∈ polePoints ↔ (28 : ℕ).gcd (s 1 0).natAbs ∈ poleDenominators := by
  classical
  constructor
  · intro hm
    obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hm
    have hDs : D.val = H.cuspOrbitOfSL2Z s := ofCusp.inj hD
    have hD2 := D.property
    rw [hDs] at hD2
    simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using hD2
  · intro h
    have hbad : ((gamma0CuspOrbitEquiv 28
        (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ poleDenominators := by
      simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
    exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- **The pole divisor**: the reduced sum of the six cusps of `X_Δ(28)` over the cusps of
`X₀(28)` with denominators 4 and 28. -/
def poles : Divisor ℂ (MeromorphicFunction Y) :=
  ∑ Q ∈ polePoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint Q

theorem poles_degree : Divisor.degree poles = 6 := by
  classical
  simp [poles, map_sum, Finset.sum_map, polePoints_card]

theorem poles_coeff (x : Y) [Decidable (x ∈ polePoints)] :
    poles.coeff (MeromorphicFunction.place x) = if x ∈ polePoints then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ polePoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ polePoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [poles, WeilDivisor.coeff_sum_ofPoint, hm]

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro Q
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective Q
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split_ifs <;> decide

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : CuspForm HG 2) (x : Y) :
    ((-poles.coeff (MeromorphicFunction.place x) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order x (ratio f) := by
  classical
  have hnonpos (y : Y) :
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
    have hc : -poles.coeff (MeromorphicFunction.place (ofCusp (H.cuspOrbitOfSL2Z s))) =
        1 - (denomOrder (s 1 0) : ℤ) := by
      simp only [poles_coeff, mem_polePoints, denomOrder, layerCount]
      split_ifs <;> norm_num
    rw [hc]
    exact ho

/-- Dividing any weight-two cusp form on `Γ_Δ(28)` by `x₁` gives a function in the Riemann–Roch
space of the degree-six divisor `poles`. -/
theorem ratio_mem (f : CuspForm HG 2) : ratio f ∈ riemannRochSpace poles := by
  by_cases hf : ratio f = 0
  · rw [hf]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hf).mpr
  intro Q
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective Q
  change -poles.coeff (MeromorphicFunction.place x) ≤ (MeromorphicFunction.place x).ord (ratio f)
  rw [← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hf]
  exact ratio_order_ge f x

end
end Paper60.OpusBases.T1R6

#print axioms Paper60.OpusBases.T1R6.poles_degree
#print axioms Paper60.OpusBases.T1R6.poles_nonneg
#print axioms Paper60.OpusBases.T1R6.ratio_mem
