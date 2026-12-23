import Paper60.OpusBases.X44.Forms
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

/-! # A divisor of degree six bounding the poles of the ratios on X₀(44)

The denominator `η(4τ)²η(44τ)² = y₃` vanishes to order four at the two cusps with denominators 4
and 44 (the cusps `1/4` and `∞`) and to order one at the four cusps over 1, 2, 11 and 22. Dividing
a weight-two cusp form by it therefore gives a function in `L(3(c₄ + c₄₄))`, of degree
`6 = 2g − 2`. The widths on the compact curve are the `Γ₀(44)` widths, since `Γ_Δ(44)` with
`Δ = ⊤` is `Γ₀(44)`.
-/

namespace Paper60.OpusBases.X44

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane CongruenceSubgroup
open Filter TauCeti.ModularForm
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The compact curve X₀(44). -/
abbrev Y := Analytic.Curve H
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 44)

theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 44 ⊤)

theorem projective_eq : Γ = Γ₀ := congrArg Analytic.projectiveGroup full_level

/-! ### Ratios -/

/-- The exponents of the denominator `η(4τ)²η(44τ)²`. -/
abbrev rD : ℕ → ℤ := etaExponent 2

theorem hkD : ∑ δ ∈ (44 : ℕ).divisors, rD δ = 2 * (2 : ℤ) := eta_weight 2

/-- The denominator `η(4τ)²η(44τ)²`. -/
def denom : CuspForm G 2 := cusp 2

theorem coe_denom : ⇑denom = fun τ : ℍ ↦ etaQuotient 44 rD τ := rfl

theorem denom_ne_zero (τ : ℍ) : denom τ ≠ 0 := cusp_ne_zero 2 τ

/-- `y₃ = η(4τ)²η(44τ)²` is the denominator. -/
theorem y_three_eq_denom : y 3 = denom := y_three

/-- The ratio of a weight-two cusp form to `η(4τ)²η(44τ)²` on the compact curve. -/
def ratio (f : CuspForm G 2) : MeromorphicFunction Y :=
  Analytic.ratioOnCurve f denom denom_ne_zero

@[simp]
theorem ratio_apply_ofQuotient (f : CuspForm G 2) (τ : ℍ) :
    ratio f (ofQuotient (Quotient.mk _ τ)) = ((f τ / denom τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ denom_ne_zero τ

@[simp]
theorem ratio_finitePart_ofQuotient (f : CuspForm G 2) (τ : ℍ) :
    (ratio f).finitePart (ofQuotient (Quotient.mk _ τ)) = f τ / denom τ :=
  MeromorphicFunction.finitePart_of_eq_coe (ratio_apply_ofQuotient f τ)

private theorem ext_ratioOnInterior {F G : MeromorphicFunction Y}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- Division by `η(4τ)²η(44τ)²` as a linear map into the meromorphic function field. -/
def ratioLinear : CuspForm G 2 →ₗ[ℂ] MeromorphicFunction Y where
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

theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 44 γ : SL(2, ℤ)) ∈ H := by
  rw [full_level]
  exact (cuspGeneratorGamma0 44 γ).property

private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = cuspWidthGamma0 44 s := by
  let E := cuspDatumGamma0 44 s
  have he : D.scaling = E.scaling := hD
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  have hi : Subgroup.CuspDatum.widthIndex coverLe D E he = 1 := by
    rw [Subgroup.CuspDatum.widthIndex_eq_relIndex,
      Subgroup.subgroupOf_eq_top.mpr (projective_eq ▸ le_rfl), Subgroup.relIndex_top_left]
  rw [hi, Nat.cast_one, one_mul] at hw
  simpa only [E, cuspDatumGamma0_width] using hw

theorem cuspPeriod (f : CuspForm G 2) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (cuspWidthGamma0 44 s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := cuspWidthGamma0 44 s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      simpa only [coe_cuspGeneratorGamma0, zpow_natCast] using cuspGenerator_mem s
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : CuspForm G 2) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : CuspForm G 2) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (cuspWidthGamma0 44 s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast cuspWidthGamma0_pos 44 s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : CuspForm G 2) (s : SL(2, ℤ)) :
    cuspFunction (cuspWidthGamma0 44 s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast cuspWidthGamma0_pos 44 s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- The cusp denominators at which `η(4τ)²η(44τ)²` has order four. -/
abbrev poleDenominators : Finset ℕ := {4, 44}

/-- The order of `η(4τ)²η(44τ)²` at a cusp with the given denominator. -/
def layerCount (g : ℕ) : ℕ := if g ∈ poleDenominators then 4 else 1

/-- The order of `η(4τ)²η(44τ)²` at the cusp `s ∞`, read from the lower-left entry of `s`. -/
def denomOrder (c : ℤ) : ℕ := layerCount ((44 : ℕ).gcd c.natAbs)

theorem denom_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 44 s : ℝ) ((denom : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (denomOrder (s 1 0) : ℕ∞) := by
  change (qExpansion (cuspWidthGamma0 44 s : ℝ)
    ((fun τ : ℍ ↦ etaQuotient 44 rD τ) ∣[(2 : ℤ)] s)).order = _
  apply etaQuotient_slash_qExpansion_order 44 rD hkD s
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 44,
      ((44 / (44 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        etaQuotientOrder 44 rD ((44 : ℕ).gcd a.val) =
      (layerCount ((44 : ℕ).gcd a.val) : ℚ) := by
    decide +kernel
  have hg : (44 : ℕ).gcd c = (44 : ℕ).gcd (c % 44) := by
    exact (Nat.gcd_rec 44 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (44 : ℕ).gcd (c ^ 2) = (44 : ℕ).gcd ((c % 44) ^ 2) := by
    rw [Nat.gcd_rec 44 (c ^ 2), Nat.gcd_rec 44 ((c % 44) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← etaQuotientOrder_gcd]
  change ((44 / (44 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    etaQuotientOrder 44 rD ((44 : ℕ).gcd c) = ((layerCount ((44 : ℕ).gcd c) : ℕ) : ℚ)
  rw [hg₂, hg]
  exact check ⟨c % 44, Nat.mod_lt _ (by decide)⟩

/-- At the cusp represented by a normalized integral scaling, the ratio has order at least one
minus the order of the denominator. -/
private theorem ratio_order_at_cusp (f : CuspForm G 2) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (cuspWidthGamma0 44 s : ℝ) (slashed denom s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (ratio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := cuspWidthGamma0 44 s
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
theorem ratio_order_cuspOrbitOfSL2Z (f : CuspForm G 2) (s : SL(2, ℤ)) :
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

theorem cuspOrbitMap_bijective : Function.Bijective (Subgroup.cuspOrbitMap coverLe) := by
  have key : ∀ (K : Subgroup PSL(2, ℝ)) (hK : Γ ≤ K), Γ = K →
      Function.Bijective (Subgroup.cuspOrbitMap hK) := by
    intro K hK e
    subst e
    rw [show Subgroup.cuspOrbitMap hK = id from Subgroup.cuspOrbitMap_self]
    exact Function.bijective_id
  exact key _ coverLe projective_eq

/-- The two cusps of X₀(44) over 4 and 44. -/
abbrev poleCusps : Type :=
  {C : Γ.CuspOrbit //
    ((gamma0CuspOrbitEquiv 44 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ poleDenominators}

private abbrev poleBaseCusps : Type :=
  {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 44 C).1 : ℕ) ∈ poleDenominators}

private theorem poleBaseCusps_card : Nat.card poleBaseCusps = 2 := by
  let B := {g : (44 : ℕ).divisors // (g.val : ℕ) ∈ poleDenominators}
  let T (g : (44 : ℕ).divisors) := (ZMod (Nat.gcd g.val (44 / g.val)))ˣ
  let E : poleBaseCusps ≃ Σ g : B, T g.val :=
    (Equiv.subtypeEquiv (gamma0CuspOrbitEquiv 44) (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv T (fun g => g.val ∈ poleDenominators))
  have chk : (∑ g : B, Nat.totient (Nat.gcd g.val.val (44 / g.val.val))) = 2 := by decide +kernel
  rw [Nat.card_congr E, Nat.card_sigma, ← chk]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : NeZero (Nat.gcd g.val.val (44 / g.val.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.val.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem poleCusps_card : Nat.card poleCusps = 2 := by
  rw [← poleBaseCusps_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ cuspOrbitMap_bijective)
    (fun _ => Iff.rfl))

private instance : Finite poleCusps := by
  unfold poleCusps
  infer_instance

private instance : Fintype poleCusps := Fintype.ofFinite _

/-- The two cusps as points of the curve. -/
def polePoints : Finset Y := by
  classical
  exact Finset.univ.image (fun C : poleCusps => ofCusp C.val)

theorem polePoints_card : polePoints.card = 2 := by
  classical
  unfold polePoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, poleCusps_card]

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 44).cuspOrbitOfSL2Z s := by
  apply Subtype.ext
  rfl

theorem mem_polePoints (s : SL(2, ℤ)) :
    ofCusp (H.cuspOrbitOfSL2Z s) ∈ polePoints ↔ (44 : ℕ).gcd (s 1 0).natAbs ∈ poleDenominators := by
  classical
  constructor
  · intro hm
    obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hm
    have hDs : D.val = H.cuspOrbitOfSL2Z s := ofCusp.inj hD
    have hD2 := D.property
    rw [hDs] at hD2
    simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using hD2
  · intro h
    have hbad : ((gamma0CuspOrbitEquiv 44
        (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ poleDenominators := by
      simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
    exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The reduced divisor of the two cusps over 4 and 44. -/
def poleLayer : Divisor ℂ (MeromorphicFunction Y) :=
  ∑ Q ∈ polePoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint Q

theorem poleLayer_degree : Divisor.degree poleLayer = 2 := by
  classical
  simp [poleLayer, map_sum, Finset.sum_map, polePoints_card]

theorem poleLayer_coeff (x : Y) [Decidable (x ∈ polePoints)] :
    poleLayer.coeff (MeromorphicFunction.place x) = if x ∈ polePoints then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ polePoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ polePoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [poleLayer, WeilDivisor.coeff_sum_ofPoint, hm]

theorem poleLayer_nonneg : 0 ≤ poleLayer := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro Q
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective Q
  change 0 ≤ poleLayer.coeff (MeromorphicFunction.place x)
  rw [poleLayer_coeff]
  split_ifs <;> decide

/-- The pole divisor `3(c₄ + c₄₄)`, of degree six. -/
def poles : Divisor ℂ (MeromorphicFunction Y) := poleLayer + poleLayer + poleLayer

theorem poles_degree : Divisor.degree poles = 6 := by
  simp only [poles, map_add, poleLayer_degree]
  norm_num

theorem poles_nonneg : 0 ≤ poles :=
  add_nonneg (add_nonneg poleLayer_nonneg poleLayer_nonneg) poleLayer_nonneg

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : CuspForm G 2) (x : Y) :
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
      simp only [poles, WeilDivisor.coeff_add, poleLayer_coeff, mem_polePoints, denomOrder,
        layerCount]
      split_ifs <;> norm_num
    rw [hc]
    exact ho

/-- Dividing any weight-two cusp form by `η(4τ)²η(44τ)²` gives a function in the Riemann–Roch space of the
degree-six divisor `poles`. -/
theorem ratio_mem (f : CuspForm G 2) : ratio f ∈ riemannRochSpace poles := by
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
end Paper60.OpusBases.X44
