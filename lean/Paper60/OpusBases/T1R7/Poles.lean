import Paper60.OpusBases.T1R7.Forms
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

/-! # A divisor of degree six bounding the poles of the ratios on `X_Δ(28)` (Table 1, row 7)

The cover `X_Δ(28) → X₀(28)` has degree two and is ramified exactly at the two cusps with
`gcd(28, c) ∈ {2, 14}` (`OpusFour.Ramified28`): there the width of `Γ_Δ(28)` is twice that of
`Γ₀(28)` (`normalizedWidth`), and there is one cusp of `X_Δ(28)` over each of them.

The denominator `W = e₁ = η₁⁻¹η₂⁴η₄⁻¹η₇⁻¹η₁₄⁴η₂₈⁻¹ = y₁` has order `2` (in the local parameter of
`X₀(28)`) at the cusps over `2` and `14` and order `1` at the others. In the local parameter of
`X_Δ(28)` it therefore has order `4` at the two ramified cusps and order `1` at the eight others.
Dividing a weight-two cusp form by it gives a function with poles of order at most `3` at the
two ramified cusps and no other poles: it lies in `L(D)`, `D = 3·(P₂ + P₁₄)`, of degree
`6 = 2g − 2` (`poles_degree`). -/

namespace Paper60.OpusBases.T1R7

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane CongruenceSubgroup
open Filter TauCeti.ModularForm
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient MulAction
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The compact curve `X_Δ(28)`. -/
abbrev Y := Analytic.Curve H
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 28)

theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 28 Da)

/-! ### Widths -/

/-- The ratio of the width of `Γ_Δ(28)` to that of `Γ₀(28)` at the cusp `s ∞`. -/
def mult (s : SL(2, ℤ)) : ℕ := if OpusFour.Ramified28.ramified s then 2 else 1

/-- The width of `Γ_Δ(28)` at the cusp `s ∞`. -/
def widthX (s : SL(2, ℤ)) : ℕ := mult s * cuspWidthGamma0 28 s

theorem mult_pos (s : SL(2, ℤ)) : 0 < mult s := by
  unfold mult
  split <;> norm_num

theorem widthX_pos (s : SL(2, ℤ)) : 0 < widthX s :=
  Nat.mul_pos (mult_pos s) (cuspWidthGamma0_pos 28 s)

/-- The `mult`-th power of the cusp generator of `Γ₀(28)` lies in `Γ_Δ(28)`. -/
theorem cuspGenerator_pow_mem (s : SL(2, ℤ)) :
    s * ModularGroup.T ^ (widthX s : ℤ) * s⁻¹ ∈ H := by
  have hexp : ((widthX s : ℕ) : ℤ) = (cuspWidthGamma0 28 s : ℤ) * (mult s : ℤ) := by
    unfold widthX
    push_cast
    ring
  have he : s * ModularGroup.T ^ (widthX s : ℤ) * s⁻¹ =
      ((cuspGeneratorGamma0 28 s : SL(2, ℤ))) ^ mult s := by
    rw [coe_cuspGeneratorGamma0, conj_pow, ← zpow_natCast (ModularGroup.T ^ _), ← zpow_mul, hexp]
  rw [he]
  unfold mult
  split_ifs with h
  · have := OpusFour.Ramified28.cuspGenerator_sq_mem s
    rwa [Subgroup.coe_pow] at this
  · rw [pow_one]
    exact (OpusFour.Ramified28.cuspGenerator_mem_iff s).mpr h

/-- The stabilizer index at a ramified cusp: the generator lies outside `Γ_Δ(28)`, its square
inside. -/
private theorem relIndex_ramified (s : SL(2, ℤ)) (hs : OpusFour.Ramified28.ramified s) :
    (Γ.subgroupOf Γ₀).relIndex (stabilizer Γ₀ (cuspDatumGamma0 28 s).cusp) = 2 := by
  let E := cuspDatumGamma0 28 s
  let K := Γ.subgroupOf Γ₀
  let g₀ : Γ₀ := E.generator
  have hg₀ : ((g₀ : Γ₀) : PSL(2, ℝ)) = sl2zToPSL2R (cuspGeneratorGamma0 28 s) :=
    cuspDatumGamma0_generator 28 s
  have hg₀K : g₀ ∉ K := by
    intro h
    have h' : ((g₀ : Γ₀) : PSL(2, ℝ)) ∈ Γ := h
    rw [hg₀] at h'
    exact (OpusFour.Ramified28.cuspGenerator_mem_iff s).mp
      (OpusFour.Ramified28.mem_of_map_mem h') hs
  have hg₀2 : g₀ ^ (2 : ℤ) ∈ K := by
    change ((g₀ ^ (2 : ℤ) : Γ₀) : PSL(2, ℝ)) ∈ Γ
    rw [Subgroup.coe_zpow, hg₀, ← map_zpow, zpow_two, ← pow_two]
    have := OpusFour.Ramified28.cuspGenerator_sq_mem s
    rw [Subgroup.coe_pow] at this
    exact Subgroup.mem_map_of_mem _ this
  have hinf : K ⊓ stabilizer Γ₀ E.cusp = Subgroup.zpowers (g₀ ^ (2 : ℤ)) := by
    apply le_antisymm
    · rintro x ⟨hxK, hxs⟩
      rw [← E.zpowers_generator] at hxs
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxs
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
      · exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← zpow_mul]⟩
      · exfalso
        apply hg₀K
        have h1 : (g₀ ^ (2 : ℤ)) ^ (-m) ∈ K := K.zpow_mem hg₀2 (-m)
        have h2 := K.mul_mem h1 hxK
        rwa [← zpow_mul, ← zpow_add, show 2 * -m + (2 * m + 1) = 1 by ring, zpow_one] at h2
    · rw [Subgroup.zpowers_le]
      refine ⟨hg₀2, ?_⟩
      rw [← E.zpowers_generator]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  rw [← Subgroup.inf_relIndex_right, hinf, ← E.zpowers_generator, Subgroup.relIndex_zpowers_zpow,
    E.orderOf_generator_eq_zero]
  rfl

private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = widthX s := by
  let E := cuspDatumGamma0 28 s
  have he : D.scaling = E.scaling := hD
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  rw [Subgroup.CuspDatum.widthIndex_eq_relIndex] at hw
  have hi : (Γ.subgroupOf Γ₀).relIndex (stabilizer Γ₀ E.cusp) = mult s := by
    unfold mult
    split_ifs with h
    · exact relIndex_ramified s h
    · rw [_root_.Subgroup.relIndex_eq_one]
      exact OpusFour.Ramified28.cusp_stabilizer_le s h
  rw [hi, cuspDatumGamma0_width] at hw
  rw [hw, widthX]
  push_cast
  ring

/-! ### The denominator -/

/-- The denominator `W = e₁`. -/
def denom : CuspForm G 2 := cusp 1

theorem denom_ne_zero (τ : ℍ) : denom τ ≠ 0 := cusp_ne_zero 1 τ

/-- Tau Ceti's order computation for an eta quotient, at any multiple of the `Γ₀(28)` width. -/
theorem etaQuotient_slash_qExpansion_order_mul (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ (28 : ℕ).divisors, r δ = 2 * k) (σ : SL(2, ℤ)) (m : ℕ) (hm : 0 < m) {n : ℕ}
    (hn : ((m * cuspWidthGamma0 28 σ : ℕ) : ℚ) * etaQuotientOrder 28 r (σ 1 0) = n) :
    (UpperHalfPlane.qExpansion ((m * cuspWidthGamma0 28 σ : ℕ) : ℝ)
      ((fun τ : ℍ ↦ etaQuotient 28 r τ) ∣[k] σ)).order = n := by
  have hw : (0 : ℝ) < ((m * cuspWidthGamma0 28 σ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hm (cuspWidthGamma0_pos 28 σ)
  have key := etaQuotient_slash_apply_cuspWidthGamma0_vadd 28 r hk σ
  have hstep (j : ℕ) (τ : ℍ) :
      ((fun τ : ℍ ↦ etaQuotient 28 r τ) ∣[k] σ) (((j * cuspWidthGamma0 28 σ : ℕ) : ℝ) +ᵥ τ) =
        Complex.exp (2 * Real.pi * Complex.I *
          (cuspWidthGamma0 28 σ * etaQuotientOrder 28 r (σ 1 0))) ^ j *
          ((fun τ : ℍ ↦ etaQuotient 28 r τ) ∣[k] σ) τ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (((j + 1) * cuspWidthGamma0 28 σ : ℕ) : ℝ) +ᵥ τ =
          (cuspWidthGamma0 28 σ : ℝ) +ᵥ ((((j * cuspWidthGamma0 28 σ : ℕ) : ℝ)) +ᵥ τ) := by
        rw [vadd_vadd]
        congr 1
        push_cast
        ring
      rw [e, key, ih, pow_succ]
      ring
  have hc : Complex.exp (2 * Real.pi * Complex.I *
      (cuspWidthGamma0 28 σ * etaQuotientOrder 28 r (σ 1 0))) ^ m = 1 := by
    rw [← Complex.exp_natCast_mul]
    have : ((m : ℂ) * (2 * Real.pi * Complex.I *
        (cuspWidthGamma0 28 σ * etaQuotientOrder 28 r (σ 1 0)))) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have hn' : ((m * cuspWidthGamma0 28 σ : ℕ) : ℂ) *
          (etaQuotientOrder 28 r (σ 1 0) : ℂ) = n := by
        exact_mod_cast hn
      push_cast at hn'
      linear_combination (2 * Real.pi * Complex.I) * hn'
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have hper : Function.Periodic (((fun τ : ℍ ↦ etaQuotient 28 r τ) ∣[k] σ) ∘
      UpperHalfPlane.ofComplex) ((m * cuspWidthGamma0 28 σ : ℕ) : ℝ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    rw [hstep m τ, hc, one_mul]
  have hL : (etaQuotientOrder 28 r (σ 1 0) : ℝ) = n / ((m * cuspWidthGamma0 28 σ : ℕ) : ℝ) := by
    rw [eq_div_iff hw.ne', mul_comm]
    exact_mod_cast hn
  refine TauCeti.qExpansion_order_eq_of_orderAtInfty_eq hw hper
    (by rw [ModularForm.SL_slash]; exact (mdifferentiable_etaQuotient 28 r).slash k _)
    ((isBoundedAtImInfty_etaQuotient_slash_iff 28 r hk σ).mpr ?_)
    (by rw [orderAtInfty_etaQuotient_slash 28 r hk σ, hL])
  exact_mod_cast hL ▸ div_nonneg n.cast_nonneg hw.le

/-- The cusp denominators over which `X_Δ(28) → X₀(28)` is ramified. -/
abbrev poleDenominators : Finset ℕ := {2, 14}

/-- The order of the denominator `W` at the cusp `s ∞`, in the local parameter of `X_Δ(28)`,
read from the lower-left entry of `s`: `4` at the two ramified cusps, `1` elsewhere. -/
def denomOrder (c : ℤ) : ℕ := if (28 : ℕ).gcd c.natAbs ∈ poleDenominators then 4 else 1

theorem denom_order (s : SL(2, ℤ)) :
    (qExpansion (widthX s : ℝ) ((denom : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (denomOrder (s 1 0) : ℕ∞) := by
  change (qExpansion ((mult s * cuspWidthGamma0 28 s : ℕ) : ℝ)
    ((fun τ : ℍ ↦ etaQuotient 28 (etaExponent 1) τ) ∣[(2 : ℤ)] s)).order = _
  apply etaQuotient_slash_qExpansion_order_mul (etaExponent 1) (eta_weight 1) s (mult s)
    (mult_pos s)
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 28,
      (((if (28 : ℕ).gcd a.val ∈ ({2, 14} : Finset ℕ) then 2 else 1) *
          (28 / (28 : ℕ).gcd (a.val ^ 2)) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 28 (etaExponent 1) ((28 : ℕ).gcd a.val) =
      if (28 : ℕ).gcd a.val ∈ ({2, 14} : Finset ℕ) then 4 else 1 := by
    decide +kernel
  have hg : (28 : ℕ).gcd c = (28 : ℕ).gcd (c % 28) := by
    exact (Nat.gcd_rec 28 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (28 : ℕ).gcd (c ^ 2) = (28 : ℕ).gcd ((c % 28) ^ 2) := by
    rw [Nat.gcd_rec 28 (c ^ 2), Nat.gcd_rec 28 ((c % 28) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  have hm : mult s = if (28 : ℕ).gcd c ∈ ({2, 14} : Finset ℕ) then 2 else 1 := rfl
  rw [hm]
  change ((((if (28 : ℕ).gcd c ∈ ({2, 14} : Finset ℕ) then 2 else 1) *
      (28 / (28 : ℕ).gcd (c ^ 2)) : ℕ)) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 28 (etaExponent 1) ((28 : ℕ).gcd c) =
      ((if (28 : ℕ).gcd c ∈ ({2, 14} : Finset ℕ) then 4 else 1 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact_mod_cast check ⟨c % 28, Nat.mod_lt _ (by decide)⟩

/-! ### Ratios -/

/-- The ratio of a weight-two cusp form to `W` on the compact curve. -/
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

/-- Division by `W` as a linear map into the meromorphic function field. -/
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

theorem cuspPeriod (f : CuspForm G 2) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (widthX s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := widthX s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      simpa only [zpow_natCast] using cuspGenerator_pow_mem s
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : CuspForm G 2) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : CuspForm G 2) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (widthX s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast widthX_pos s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : CuspForm G 2) (s : SL(2, ℤ)) :
    cuspFunction (widthX s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast widthX_pos s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- At the cusp represented by a normalized integral scaling, the ratio has order at least one
minus the order of the denominator in the local parameter of `X_Δ(28)`. -/
private theorem ratio_order_at_cusp (f : CuspForm G 2) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (widthX s : ℝ) (slashed denom s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (ratio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := widthX s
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

/-- The two cusps of `X_Δ(28)` over the ramified cusps `1/2` and `1/14` of `X₀(28)`. -/
abbrev poleCusps : Type :=
  {C : Γ.CuspOrbit //
    ((gamma0CuspOrbitEquiv 28 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ poleDenominators}

theorem poleCusps_card : Nat.card poleCusps = 2 := by
  classical
  let B := {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 28 C).1 : ℕ) ∈ poleDenominators}
  let E : (Σ C : B, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃ poleCusps :=
    Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  have : Finite B := by unfold B; infer_instance
  let : Fintype B := Fintype.ofFinite _
  let _ (C : Γ₀.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap coverLe C
  have hk (C : B) : Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val} = 1 := by
    rw [OpusFour.Ramified28.cuspFiber_card C.val]
    simp only [C.property, ↓reduceIte]
  rw [← Nat.card_congr E, Nat.card_sigma, Finset.sum_congr rfl (fun C _ ↦ hk C),
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact OpusFour.Ramified28.ramified_card

private instance : Finite poleCusps := by
  unfold poleCusps
  infer_instance

private instance : Fintype poleCusps := Fintype.ofFinite _

/-- The two ramified cusps as points of the curve. -/
def polePoints : Finset Y := by
  classical
  exact Finset.univ.image (fun C : poleCusps => ofCusp C.val)

theorem polePoints_card : polePoints.card = 2 := by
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

/-- The reduced divisor of the two ramified cusps. -/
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

/-- The pole divisor `3·(P₂ + P₁₄)`, three times the two ramified cusps. -/
def poles : Divisor ℂ (MeromorphicFunction Y) := 3 • poleLayer

theorem poles_degree : Divisor.degree poles = 6 := by
  rw [poles, map_nsmul, poleLayer_degree]
  rfl

theorem poles_coeff (x : Y) [Decidable (x ∈ polePoints)] :
    poles.coeff (MeromorphicFunction.place x) = if x ∈ polePoints then 3 else 0 := by
  rw [poles, WeilDivisor.coeff_nsmul, poleLayer_coeff]
  split_ifs <;> norm_num

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro Q
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective Q
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split_ifs <;> decide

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
      simp only [poles_coeff, mem_polePoints, denomOrder]
      split_ifs <;> norm_num
    rw [hc]
    exact ho

/-- Dividing any weight-two cusp form by `W` gives a function in the Riemann–Roch space of the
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
end Paper60.OpusBases.T1R7

#print axioms Paper60.OpusBases.T1R7.poles_degree
#print axioms Paper60.OpusBases.T1R7.ratio_mem
