import Paper60.OpusFour.Row29.FormsModular
import Paper60.Row40.Poles
import Paper60.NearHurwitzWork.Level96
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # dim S₂(Γ_Δ(60)) ≤ 15, Table 1 row 29

Port of `Table1Row21/DimensionX` to the genus-15 curve X = X_Δ(60), Δ = ⟨−1, 43, 11⟩. The cover
X → X₀(60) is ramified at the cusps with `gcd(60, c) ∈ {2, 6, 10, 30}`, where the width is
doubled (`X0Batch.Ramified60`). The denominator is the plus form `η₁η₁₂η₁₅η₂₀`. In the local
parameter of X it has order three at the 8 cusps over `gcd(60, c) ∈ {1, 12, 15, 20}` and order two
at the other 12 cusps. So the ratios lie in the Riemann–Roch space of the divisor
`∑_{all cusps} [C] + ∑_{8 cusps} [C]` of degree 20 + 8 = 28 = 2·15 − 2, and Clifford's theorem
bounds it by 15. -/

namespace Paper60.OpusFour.Row29.DimX

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane CongruenceSubgroup Filter
open TauCeti.ModularForm
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient MulAction
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The genus-15 curve. -/
abbrev XX := Analytic.Curve (gammaDelta 60 Da)

/-! ### Widths -/

/-- The ratio of the width of Γ_Δ(60) to that of Γ₀(60) at the cusp `s ∞`. -/
def mult (s : SL(2, ℤ)) : ℕ := if Paper60.X0Batch.Ramified60.ramified s then 2 else 1

/-- The width of Γ_Δ(60) at the cusp `s ∞`. -/
def widthX (s : SL(2, ℤ)) : ℕ := mult s * cuspWidthGamma0 60 s

theorem mult_pos (s : SL(2, ℤ)) : 0 < mult s := by
  unfold mult
  split <;> norm_num

theorem widthX_pos (s : SL(2, ℤ)) : 0 < widthX s :=
  Nat.mul_pos (mult_pos s) (cuspWidthGamma0_pos 60 s)

/-- The `mult`-th power of the cusp generator of Γ₀(60) lies in Γ_Δ(60). -/
theorem cuspGenerator_pow_mem (s : SL(2, ℤ)) :
    s * ModularGroup.T ^ (widthX s : ℤ) * s⁻¹ ∈ gammaDelta 60 Da := by
  have hexp : ((widthX s : ℕ) : ℤ) = (cuspWidthGamma0 60 s : ℤ) * (mult s : ℤ) := by
    unfold widthX
    push_cast
    ring
  have he : s * ModularGroup.T ^ (widthX s : ℤ) * s⁻¹ =
      ((cuspGeneratorGamma0 60 s : SL(2, ℤ))) ^ mult s := by
    rw [coe_cuspGeneratorGamma0, conj_pow, ← zpow_natCast (ModularGroup.T ^ _), ← zpow_mul, hexp]
  rw [he]
  unfold mult
  split_ifs with h
  · have := Paper60.X0Batch.Ramified60.cuspGenerator_sq_mem s
    rwa [Subgroup.coe_pow] at this
  · rw [pow_one]
    exact (Paper60.X0Batch.Ramified60.cuspGenerator_mem_iff s).mpr h

private abbrev H := gammaDelta 60 Da
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 60)
theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 60 Da)

/-- The stabilizer index at a ramified cusp: the generator lies outside Γ_Δ(60), its square
inside. -/
private theorem relIndex_ramified (s : SL(2, ℤ)) (hs : Paper60.X0Batch.Ramified60.ramified s) :
    (Γ.subgroupOf Γ₀).relIndex (stabilizer Γ₀ (cuspDatumGamma0 60 s).cusp) = 2 := by
  let E := cuspDatumGamma0 60 s
  let K := Γ.subgroupOf Γ₀
  let g₀ : Γ₀ := E.generator
  have hg₀ : ((g₀ : Γ₀) : PSL(2, ℝ)) = sl2zToPSL2R (cuspGeneratorGamma0 60 s) :=
    cuspDatumGamma0_generator 60 s
  have hg₀K : g₀ ∉ K := by
    intro h
    have h' : ((g₀ : Γ₀) : PSL(2, ℝ)) ∈ Γ := h
    rw [hg₀] at h'
    exact (Paper60.X0Batch.Ramified60.cuspGenerator_mem_iff s).mp (Paper60.X0Batch.Ramified60.mem_of_map_mem h') hs
  have hg₀2 : g₀ ^ (2 : ℤ) ∈ K := by
    change ((g₀ ^ (2 : ℤ) : Γ₀) : PSL(2, ℝ)) ∈ Γ
    rw [Subgroup.coe_zpow, hg₀, ← map_zpow, zpow_two, ← pow_two]
    have := Paper60.X0Batch.Ramified60.cuspGenerator_sq_mem s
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
  let E := cuspDatumGamma0 60 s
  have he : D.scaling = E.scaling := hD
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  rw [Subgroup.CuspDatum.widthIndex_eq_relIndex] at hw
  have hi : (Γ.subgroupOf Γ₀).relIndex (stabilizer Γ₀ E.cusp) = mult s := by
    unfold mult
    split_ifs with h
    · exact relIndex_ramified s h
    · rw [_root_.Subgroup.relIndex_eq_one]
      exact Paper60.X0Batch.Ramified60.cusp_stabilizer_le s h
  rw [hi, cuspDatumGamma0_width] at hw
  rw [hw, widthX]
  push_cast
  ring

/-! ### The denominator -/

/-- The denominator: the plus form `η₁η₁₂η₁₅η₂₀`. -/
noncomputable def denomX : SX := plusPiece 2

theorem denomX_ne_zero (z : ℍ) : denomX z ≠ 0 := plusPiece_ne_zero 2 z

/-- Tau Ceti's order computation for an eta quotient, at any multiple of the Γ₀ width. -/
theorem etaQuotient_slash_qExpansion_order_mul (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ (60 : ℕ).divisors, r δ = 2 * k) (σ : SL(2, ℤ)) (m : ℕ) (hm : 0 < m) {n : ℕ}
    (hn : ((m * cuspWidthGamma0 60 σ : ℕ) : ℚ) * etaQuotientOrder 60 r (σ 1 0) = n) :
    (UpperHalfPlane.qExpansion ((m * cuspWidthGamma0 60 σ : ℕ) : ℝ)
      ((fun τ : ℍ ↦ etaQuotient 60 r τ) ∣[k] σ)).order = n := by
  have hw : (0 : ℝ) < ((m * cuspWidthGamma0 60 σ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hm (cuspWidthGamma0_pos 60 σ)
  have key := etaQuotient_slash_apply_cuspWidthGamma0_vadd 60 r hk σ
  have hstep (j : ℕ) (τ : ℍ) :
      ((fun τ : ℍ ↦ etaQuotient 60 r τ) ∣[k] σ) (((j * cuspWidthGamma0 60 σ : ℕ) : ℝ) +ᵥ τ) =
        Complex.exp (2 * Real.pi * Complex.I *
          (cuspWidthGamma0 60 σ * etaQuotientOrder 60 r (σ 1 0))) ^ j *
          ((fun τ : ℍ ↦ etaQuotient 60 r τ) ∣[k] σ) τ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (((j + 1) * cuspWidthGamma0 60 σ : ℕ) : ℝ) +ᵥ τ =
          (cuspWidthGamma0 60 σ : ℝ) +ᵥ ((((j * cuspWidthGamma0 60 σ : ℕ) : ℝ)) +ᵥ τ) := by
        rw [vadd_vadd]
        congr 1
        push_cast
        ring
      rw [e, key, ih, pow_succ]
      ring
  have hc : Complex.exp (2 * Real.pi * Complex.I *
      (cuspWidthGamma0 60 σ * etaQuotientOrder 60 r (σ 1 0))) ^ m = 1 := by
    rw [← Complex.exp_natCast_mul]
    have : ((m : ℂ) * (2 * Real.pi * Complex.I *
        (cuspWidthGamma0 60 σ * etaQuotientOrder 60 r (σ 1 0)))) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have hn' : ((m * cuspWidthGamma0 60 σ : ℕ) : ℂ) *
          (etaQuotientOrder 60 r (σ 1 0) : ℂ) = n := by
        exact_mod_cast hn
      push_cast at hn'
      linear_combination (2 * Real.pi * Complex.I) * hn'
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have hper : Function.Periodic (((fun τ : ℍ ↦ etaQuotient 60 r τ) ∣[k] σ) ∘
      UpperHalfPlane.ofComplex) ((m * cuspWidthGamma0 60 σ : ℕ) : ℝ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    rw [hstep m τ, hc, one_mul]
  have hL : (etaQuotientOrder 60 r (σ 1 0) : ℝ) = n / ((m * cuspWidthGamma0 60 σ : ℕ) : ℝ) := by
    rw [eq_div_iff hw.ne', mul_comm]
    exact_mod_cast hn
  refine TauCeti.qExpansion_order_eq_of_orderAtInfty_eq hw hper
    (by rw [ModularForm.SL_slash]; exact (mdifferentiable_etaQuotient 60 r).slash k _)
    ((isBoundedAtImInfty_etaQuotient_slash_iff 60 r hk σ).mpr ?_)
    (by rw [orderAtInfty_etaQuotient_slash 60 r hk σ, hL])
  exact_mod_cast hL ▸ div_nonneg n.cast_nonneg hw.le

/-- The order of the denominator in the local parameter of X. -/
def etaDenominatorOrder (c : ℤ) : ℕ :=
  if (60 : ℕ).gcd c.natAbs ∈ ({1, 12, 15, 20} : Finset ℕ) then 3 else 2

theorem denomX_order (s : SL(2, ℤ)) :
    (qExpansion (widthX s : ℝ) ((denomX : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (etaDenominatorOrder (s 1 0) : ℕ∞) := by
  change (qExpansion ((mult s * cuspWidthGamma0 60 s : ℕ) : ℝ)
    ((fun τ : ℍ ↦ etaQuotient 60 (plusExponent 2) τ) ∣[(2 : ℤ)] s)).order = _
  apply etaQuotient_slash_qExpansion_order_mul (plusExponent 2) (plus_weight 2) s (mult s)
    (mult_pos s)
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 60,
      (((if (60 : ℕ).gcd a.val ∈ ({2, 6, 10, 30} : Finset ℕ) then 2 else 1) *
          (60 / (60 : ℕ).gcd (a.val ^ 2)) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 60 (plusExponent 2) ((60 : ℕ).gcd a.val) =
      if (60 : ℕ).gcd a.val ∈ ({1, 12, 15, 20} : Finset ℕ) then 3 else 2 := by
    decide +kernel
  have hg : (60 : ℕ).gcd c = (60 : ℕ).gcd (c % 60) := by
    exact (Nat.gcd_rec 60 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (60 : ℕ).gcd (c ^ 2) = (60 : ℕ).gcd ((c % 60) ^ 2) := by
    rw [Nat.gcd_rec 60 (c ^ 2), Nat.gcd_rec 60 ((c % 60) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((((if (60 : ℕ).gcd c ∈ ({2, 6, 10, 30} : Finset ℕ) then 2 else 1) *
      (60 / (60 : ℕ).gcd (c ^ 2)) : ℕ)) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 60 (plusExponent 2) ((60 : ℕ).gcd c) =
      ((if (60 : ℕ).gcd c ∈ ({1, 12, 15, 20} : Finset ℕ) then 3 else 2 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact_mod_cast check ⟨c % 60, Nat.mod_lt _ (by decide)⟩

/-- The ratio of a weight-two cusp form to the denominator on the genus-15 curve. -/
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

/-- Dividing cusp forms by the denominator is an injective linear map into the meromorphic
function field of the compact curve. -/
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

/-! ### Orders at the cusps -/

theorem cuspPeriod (f : SX) (s : SL(2, ℤ)) :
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

private def slashed (f : SX) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : SX) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (widthX s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast widthX_pos s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : SX) (s : SL(2, ℤ)) :
    cuspFunction (widthX s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast widthX_pos s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- At the cusp represented by a normalized integral scaling, the ratio has order at least one
minus the denominator's order in the local parameter. -/
private theorem ratio_order_at_cusp (f : SX) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (widthX s : ℝ) (slashed denomX s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (ratio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := widthX s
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

/-- At every cusp the pole order is at most the order of the denominator minus one. -/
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

/-! ### The pole divisor -/

private abbrev highDenominators : Finset ℕ := {1, 12, 15, 20}

/-- The upstairs cusps over the denominators where the ratios can have double poles. -/
abbrev highCusps : Type :=
  {C : Γ.CuspOrbit // ((gamma0CuspOrbitEquiv 60 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈
    highDenominators}

private theorem card_upstairs (P : Finset ℕ) (k : ℕ)
    (hk : ∀ C : Γ₀.CuspOrbit, ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P →
      Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = k) :
    Nat.card {C : Γ.CuspOrbit //
      ((gamma0CuspOrbitEquiv 60 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P} =
      k * Nat.card {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P} := by
  classical
  let B := {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P}
  let E : (Σ C : B, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃
      {C : Γ.CuspOrbit //
        ((gamma0CuspOrbitEquiv 60 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P} :=
    Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  have : Finite B := by unfold B; infer_instance
  let : Fintype B := Fintype.ofFinite _
  let _ (C : Γ₀.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap coverLe C
  rw [← Nat.card_congr E, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun C _ ↦ hk C.val C.property), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]

theorem highCusps_card : Nat.card highCusps = 8 := by
  classical
  have h1 := card_upstairs highDenominators 2 (fun C hC ↦ by
    rw [Paper60.X0Batch.Ramified60.cuspFiber_card C]
    split_ifs with h
    · exfalso
      revert hC h
      generalize ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) = g
      decide +revert
    · rfl)
  rw [Paper60.X0Batch.Ramified60.card_label_mem] at h1
  unfold highCusps
  rw [h1]
  decide +kernel

private instance : Finite highCusps := by
  unfold highCusps
  infer_instance

private instance : Fintype highCusps := Fintype.ofFinite _

private instance : Fintype Γ.CuspOrbit := Fintype.ofFinite _

/-- The 20 cusps of the curve. -/
def cuspPoints : Finset XX := by
  classical
  exact Finset.univ.image (fun C : Γ.CuspOrbit => ofCusp C)

/-- The 8 cusps where the ratios can have double poles. -/
def highPoints : Finset XX := by
  classical
  exact Finset.univ.image (fun C : highCusps => ofCusp C.val)

theorem cuspPoints_card : cuspPoints.card = 20 := by
  classical
  unfold cuspPoints
  rw [Finset.card_image_of_injective _ (fun C D h => ofCusp.inj h),
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Paper60.X0Batch.Ramified60.cusps

theorem highPoints_card : highPoints.card = 8 := by
  classical
  unfold highPoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, highCusps_card]

local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType XX :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- All cusps once, and the 8 cusps over `gcd(60, c) ∈ {1, 12, 15, 20}` once more. -/
def poles : Divisor ℂ (MeromorphicFunction XX) :=
  (∑ P ∈ cuspPoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint P) +
    ∑ P ∈ highPoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint P

theorem poles_degree : Divisor.degree poles = 28 := by
  classical
  simp [poles, map_sum, Finset.sum_map, cuspPoints_card, highPoints_card]

private theorem poles_coeff (x : XX) [Decidable (x ∈ cuspPoints)] [Decidable (x ∈ highPoints)] :
    poles.coeff (MeromorphicFunction.place x) =
      (if x ∈ cuspPoints then 1 else 0) + (if x ∈ highPoints then 1 else 0) := by
  classical
  have hm (S : Finset XX) : MeromorphicFunction.place x ∈ S.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ S :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  rw [poles, WeilDivisor.coeff_add]
  simp only [WeilDivisor.coeff_sum_ofPoint, hm]

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split_ifs <;> decide

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 60).cuspOrbitOfSL2Z s := by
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
    have hall : ofCusp (H.cuspOrbitOfSL2Z s) ∈ cuspPoints :=
      Finset.mem_image.mpr ⟨H.cuspOrbitOfSL2Z s, Finset.mem_univ _, rfl⟩
    rw [poles_coeff]
    by_cases h : (60 : ℕ).gcd (s 1 0).natAbs ∈ highDenominators
    · have hbad : ((gamma0CuspOrbitEquiv 60
          (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ highDenominators := by
        simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
      have hm : ofCusp (H.cuspOrbitOfSL2Z s) ∈ highPoints :=
        Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩
      simp only [hall, hm, ↓reduceIte]
      simpa [etaDenominatorOrder, h] using ho
    · have hm : ofCusp (H.cuspOrbitOfSL2Z s) ∉ highPoints := by
        intro hm
        obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hm
        have hDs : D.val = H.cuspOrbitOfSL2Z s := ofCusp.inj hD
        have hD2 := D.property
        rw [hDs] at hD2
        apply h
        simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using hD2
      simp only [hall, hm, ↓reduceIte]
      simpa [etaDenominatorOrder, h] using ho

/-- Dividing any weight-two cusp form by the denominator gives a function in the Riemann–Roch
space of the degree-28 divisor. -/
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

theorem k_genus : TauCeti.genus ℂ (MeromorphicFunction XX) = 15 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := XX)).trans Paper60.X0Batch.Ramified60.genus_H)

/-- **dim S₂(Γ_Δ(60)) ≤ 15.** -/
theorem finrank_SX_le : Module.finrank ℂ SX ≤ 15 := by
  have hL := MeromorphicFunction.isFunctionField (X := XX)
  have hex : IsIntegrallyClosedIn ℂ (MeromorphicFunction XX) := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL poles
  have hcl := Divisor.two_mul_dim_le_degree_add_two hL hex (D := poles) (by rw [poles_degree]; norm_num)
    (by rw [poles_degree, k_genus]; norm_num)
  rw [poles_degree, Divisor.dim_def] at hcl
  let r : SX →ₗ[ℂ] riemannRochSpace poles := ratioLinear.codRestrict _ ratio_mem
  have hr : Function.Injective r := fun f g h ↦ ratioLinear_injective (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hr
  omega

/-- S₂(Γ_Δ(60)) is finite-dimensional: it injects into a Riemann–Roch space. -/
theorem finiteDimensional_SX : FiniteDimensional ℂ SX := by
  have := finiteDimensional_riemannRochSpace (MeromorphicFunction.isFunctionField (X := XX)) poles
  let r : SX →ₗ[ℂ] riemannRochSpace poles := ratioLinear.codRestrict _ ratio_mem
  exact FiniteDimensional.of_injective r fun f g h ↦ ratioLinear_injective (congrArg Subtype.val h)

end
end Paper60.OpusFour.Row29.DimX

#print axioms Paper60.OpusFour.Row29.DimX.finrank_SX_le
