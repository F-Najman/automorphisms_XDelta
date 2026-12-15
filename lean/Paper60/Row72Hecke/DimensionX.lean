import Paper60.Row72Hecke.FormsModular
import Paper60.Row40.Poles
import Paper60.NearHurwitzWork.Level96
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # dim S₂(Γ_Δ(72)) ≤ 25

Port of `Row48Hecke/DimensionX` to the genus-25 curve X of Table 1, row 34. The cover
X → X₀(72) is ramified at the cusps with `gcd(72, c) ∈ {2, 4, 6, 12, 18, 36}`, where the width of
Γ_Δ(72) is twice that of Γ₀(72).

The denominator `η₆⁴` has order, in the local parameter of X, two at the 24 cusps over
`gcd(72, c) ∈ {1, 3, 9, 4, 12, 36}`, four at the 8 cusps over `gcd(72, c) ∈ {2, 6, 18}`, and one
elsewhere. So the ratios of weight-two cusp forms lie in the Riemann–Roch space of the divisor
A + 3B of degree 24 + 3·8 = 48 = 2·25 − 2, and Clifford's theorem bounds it by 25. -/

namespace Paper60.Row72Hecke.DimX

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane CongruenceSubgroup Filter
open TauCeti.ModularForm
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient MulAction
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The genus-25 curve. -/
abbrev XX := Analytic.Curve (gammaDelta 72 Da)

/-! ### Widths -/

/-- The ratio of the width of Γ_Δ(72) to that of Γ₀(72) at the cusp `s ∞`. -/
def mult (s : SL(2, ℤ)) : ℕ := if L72a.ramified s then 2 else 1

/-- The width of Γ_Δ(72) at the cusp `s ∞`. -/
def widthX (s : SL(2, ℤ)) : ℕ := mult s * cuspWidthGamma0 72 s

theorem mult_pos (s : SL(2, ℤ)) : 0 < mult s := by
  unfold mult
  split <;> norm_num

theorem widthX_pos (s : SL(2, ℤ)) : 0 < widthX s :=
  Nat.mul_pos (mult_pos s) (cuspWidthGamma0_pos 72 s)

/-- The `mult`-th power of the cusp generator of Γ₀(72) lies in Γ_Δ(72). -/
theorem cuspGenerator_pow_mem (s : SL(2, ℤ)) :
    s * ModularGroup.T ^ (widthX s : ℤ) * s⁻¹ ∈ gammaDelta 72 Da := by
  have hexp : ((widthX s : ℕ) : ℤ) = (cuspWidthGamma0 72 s : ℤ) * (mult s : ℤ) := by
    unfold widthX
    push_cast
    ring
  have he : s * ModularGroup.T ^ (widthX s : ℤ) * s⁻¹ =
      ((cuspGeneratorGamma0 72 s : SL(2, ℤ))) ^ mult s := by
    rw [coe_cuspGeneratorGamma0, conj_pow, ← zpow_natCast (ModularGroup.T ^ _), ← zpow_mul, hexp]
  rw [he]
  unfold mult
  split_ifs with h
  · have := L72a.cuspGenerator_sq_mem s
    rwa [Subgroup.coe_pow] at this
  · rw [pow_one]
    exact (L72a.cuspGenerator_mem_iff s).mpr h

private abbrev H := gammaDelta 72 Da
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 72)
theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 72 Da)

/-- The stabilizer index at a ramified cusp: the generator lies outside Γ_Δ(72), its square
inside. -/
private theorem relIndex_ramified (s : SL(2, ℤ)) (hs : L72a.ramified s) :
    (Γ.subgroupOf Γ₀).relIndex (stabilizer Γ₀ (cuspDatumGamma0 72 s).cusp) = 2 := by
  let E := cuspDatumGamma0 72 s
  let K := Γ.subgroupOf Γ₀
  let g₀ : Γ₀ := E.generator
  have hg₀ : ((g₀ : Γ₀) : PSL(2, ℝ)) = sl2zToPSL2R (cuspGeneratorGamma0 72 s) :=
    cuspDatumGamma0_generator 72 s
  have hg₀K : g₀ ∉ K := by
    intro h
    have h' : ((g₀ : Γ₀) : PSL(2, ℝ)) ∈ Γ := h
    rw [hg₀] at h'
    exact (L72a.cuspGenerator_mem_iff s).mp (L72a.mem_of_map_mem h') hs
  have hg₀2 : g₀ ^ (2 : ℤ) ∈ K := by
    change ((g₀ ^ (2 : ℤ) : Γ₀) : PSL(2, ℝ)) ∈ Γ
    rw [Subgroup.coe_zpow, hg₀, ← map_zpow, zpow_two, ← pow_two]
    have := L72a.cuspGenerator_sq_mem s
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
  let E := cuspDatumGamma0 72 s
  have he : D.scaling = E.scaling := hD
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  rw [Subgroup.CuspDatum.widthIndex_eq_relIndex] at hw
  have hi : (Γ.subgroupOf Γ₀).relIndex (stabilizer Γ₀ E.cusp) = mult s := by
    unfold mult
    split_ifs with h
    · exact relIndex_ramified s h
    · rw [_root_.Subgroup.relIndex_eq_one]
      exact L72a.cusp_stabilizer_le s h
  rw [hi, cuspDatumGamma0_width] at hw
  rw [hw, widthX]
  push_cast
  ring

/-! ### The denominator -/

/-- The denominator: the plus form `η₆⁴`. -/
noncomputable def denomX : SX := plusPiece 0

theorem denomX_ne_zero (z : ℍ) : denomX z ≠ 0 := plusPiece_ne_zero 0 z

/-- Tau Ceti's order computation for an eta quotient, at any multiple of the Γ₀ width. -/
theorem etaQuotient_slash_qExpansion_order_mul (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ (72 : ℕ).divisors, r δ = 2 * k) (σ : SL(2, ℤ)) (m : ℕ) (hm : 0 < m) {n : ℕ}
    (hn : ((m * cuspWidthGamma0 72 σ : ℕ) : ℚ) * etaQuotientOrder 72 r (σ 1 0) = n) :
    (UpperHalfPlane.qExpansion ((m * cuspWidthGamma0 72 σ : ℕ) : ℝ)
      ((fun τ : ℍ ↦ etaQuotient 72 r τ) ∣[k] σ)).order = n := by
  have hw : (0 : ℝ) < ((m * cuspWidthGamma0 72 σ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hm (cuspWidthGamma0_pos 72 σ)
  have key := etaQuotient_slash_apply_cuspWidthGamma0_vadd 72 r hk σ
  have hstep (j : ℕ) (τ : ℍ) :
      ((fun τ : ℍ ↦ etaQuotient 72 r τ) ∣[k] σ) (((j * cuspWidthGamma0 72 σ : ℕ) : ℝ) +ᵥ τ) =
        Complex.exp (2 * Real.pi * Complex.I *
          (cuspWidthGamma0 72 σ * etaQuotientOrder 72 r (σ 1 0))) ^ j *
          ((fun τ : ℍ ↦ etaQuotient 72 r τ) ∣[k] σ) τ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (((j + 1) * cuspWidthGamma0 72 σ : ℕ) : ℝ) +ᵥ τ =
          (cuspWidthGamma0 72 σ : ℝ) +ᵥ ((((j * cuspWidthGamma0 72 σ : ℕ) : ℝ)) +ᵥ τ) := by
        rw [vadd_vadd]
        congr 1
        push_cast
        ring
      rw [e, key, ih, pow_succ]
      ring
  have hc : Complex.exp (2 * Real.pi * Complex.I *
      (cuspWidthGamma0 72 σ * etaQuotientOrder 72 r (σ 1 0))) ^ m = 1 := by
    rw [← Complex.exp_natCast_mul]
    have : ((m : ℂ) * (2 * Real.pi * Complex.I *
        (cuspWidthGamma0 72 σ * etaQuotientOrder 72 r (σ 1 0)))) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have hn' : ((m * cuspWidthGamma0 72 σ : ℕ) : ℂ) *
          (etaQuotientOrder 72 r (σ 1 0) : ℂ) = n := by
        exact_mod_cast hn
      push_cast at hn'
      linear_combination (2 * Real.pi * Complex.I) * hn'
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have hper : Function.Periodic (((fun τ : ℍ ↦ etaQuotient 72 r τ) ∣[k] σ) ∘
      UpperHalfPlane.ofComplex) ((m * cuspWidthGamma0 72 σ : ℕ) : ℝ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    rw [hstep m τ, hc, one_mul]
  have hL : (etaQuotientOrder 72 r (σ 1 0) : ℝ) = n / ((m * cuspWidthGamma0 72 σ : ℕ) : ℝ) := by
    rw [eq_div_iff hw.ne', mul_comm]
    exact_mod_cast hn
  refine TauCeti.qExpansion_order_eq_of_orderAtInfty_eq hw hper
    (by rw [ModularForm.SL_slash]; exact (mdifferentiable_etaQuotient 72 r).slash k _)
    ((isBoundedAtImInfty_etaQuotient_slash_iff 72 r hk σ).mpr ?_)
    (by rw [orderAtInfty_etaQuotient_slash 72 r hk σ, hL])
  exact_mod_cast hL ▸ div_nonneg n.cast_nonneg hw.le

/-- The order of the denominator in the local parameter of X. -/
def etaDenominatorOrder (c : ℤ) : ℕ :=
  if (72 : ℕ).gcd c.natAbs ∈ ({2, 6, 18} : Finset ℕ) then 4
  else if (72 : ℕ).gcd c.natAbs ∈ ({1, 3, 9, 4, 12, 36} : Finset ℕ) then 2 else 1

theorem denomX_order (s : SL(2, ℤ)) :
    (qExpansion (widthX s : ℝ) ((denomX : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (etaDenominatorOrder (s 1 0) : ℕ∞) := by
  change (qExpansion ((mult s * cuspWidthGamma0 72 s : ℕ) : ℝ)
    ((fun τ : ℍ ↦ etaQuotient 72 (plusExponent 0) τ) ∣[(2 : ℤ)] s)).order = _
  apply etaQuotient_slash_qExpansion_order_mul (plusExponent 0) (plus_weight 0) s (mult s)
    (mult_pos s)
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 72,
      (((if (72 : ℕ).gcd a.val ∈ ({2, 4, 6, 12, 18, 36} : Finset ℕ) then 2 else 1) *
          (72 / (72 : ℕ).gcd (a.val ^ 2)) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 72 (plusExponent 0) ((72 : ℕ).gcd a.val) =
      if (72 : ℕ).gcd a.val ∈ ({2, 6, 18} : Finset ℕ) then 4
      else if (72 : ℕ).gcd a.val ∈ ({1, 3, 9, 4, 12, 36} : Finset ℕ) then 2 else 1 := by
    decide +kernel
  have hg : (72 : ℕ).gcd c = (72 : ℕ).gcd (c % 72) := by
    exact (Nat.gcd_rec 72 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (72 : ℕ).gcd (c ^ 2) = (72 : ℕ).gcd ((c % 72) ^ 2) := by
    rw [Nat.gcd_rec 72 (c ^ 2), Nat.gcd_rec 72 ((c % 72) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((((if (72 : ℕ).gcd c ∈ ({2, 4, 6, 12, 18, 36} : Finset ℕ) then 2 else 1) *
      (72 / (72 : ℕ).gcd (c ^ 2)) : ℕ)) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 72 (plusExponent 0) ((72 : ℕ).gcd c) =
      ((if (72 : ℕ).gcd c ∈ ({2, 6, 18} : Finset ℕ) then 4
        else if (72 : ℕ).gcd c ∈ ({1, 3, 9, 4, 12, 36} : Finset ℕ) then 2 else 1 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact_mod_cast check ⟨c % 72, Nat.mod_lt _ (by decide)⟩

/-- The ratio of a weight-two cusp form to the denominator on the genus-25 curve. -/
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

/-- The cusps over a set `P` of labels. -/
abbrev cuspsOver (P : Finset ℕ) : Type :=
  {C : Γ.CuspOrbit // ((gamma0CuspOrbitEquiv 72 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P}

private theorem card_upstairs (P : Finset ℕ) (k : ℕ)
    (hk : ∀ C : Γ₀.CuspOrbit, ((gamma0CuspOrbitEquiv 72 C).1 : ℕ) ∈ P →
      Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = k) :
    Nat.card (cuspsOver P) =
      k * Nat.card {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 72 C).1 : ℕ) ∈ P} := by
  classical
  let B := {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 72 C).1 : ℕ) ∈ P}
  let E : (Σ C : B, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃
      cuspsOver P := Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  have : Finite B := by unfold B; infer_instance
  let : Fintype B := Fintype.ofFinite _
  let _ (C : Γ₀.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap coverLe C
  rw [← Nat.card_congr E, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun C _ ↦ hk C.val C.property), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]

private abbrev ramLabels : Finset ℕ := {2, 4, 6, 12, 18, 36}

private theorem fiber_unram (P : Finset ℕ) (hP : ∀ g ∈ P, g ∉ ramLabels) (C : Γ₀.CuspOrbit)
    (hC : ((gamma0CuspOrbitEquiv 72 C).1 : ℕ) ∈ P) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 4 := by
  rw [L72a.cuspFiber_card C]
  simp only [hP _ hC, ↓reduceIte]

private theorem fiber_ram (P : Finset ℕ) (hP : ∀ g ∈ P, g ∈ ramLabels) (C : Γ₀.CuspOrbit)
    (hC : ((gamma0CuspOrbitEquiv 72 C).1 : ℕ) ∈ P) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 2 := by
  rw [L72a.cuspFiber_card C]
  simp only [hP _ hC, ↓reduceIte]

private theorem card_or (P Q : Finset ℕ) (hPQ : ∀ g ∈ P, g ∉ Q) :
    Nat.card (cuspsOver (P ∪ Q)) = Nat.card (cuspsOver P) + Nat.card (cuspsOver Q) := by
  classical
  let _ : Fintype Γ.CuspOrbit := Fintype.ofFinite _
  have hsplit := Fintype.card_subtype_or_disjoint
    (fun C : Γ.CuspOrbit ↦ ((gamma0CuspOrbitEquiv 72 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P)
    (fun C : Γ.CuspOrbit ↦ ((gamma0CuspOrbitEquiv 72 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ Q)
    (fun r h1 h2 C hC ↦ hPQ _ (h1 C hC) (h2 C hC))
  unfold cuspsOver
  simp only [Finset.mem_union]
  rw [Nat.card_eq_fintype_card, hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]

theorem cardA : Nat.card (cuspsOver {1, 3, 9, 4, 12, 36}) = 24 := by
  have hu := card_upstairs {1, 3, 9} 4 (fiber_unram _ (by decide))
  have hr := card_upstairs {4, 12, 36} 2 (fiber_ram _ (by decide))
  rw [L72a.card_label_mem] at hu hr
  have e : ({1, 3, 9, 4, 12, 36} : Finset ℕ) = {1, 3, 9} ∪ {4, 12, 36} := by decide
  rw [e, card_or _ _ (by decide), hu, hr]
  decide +kernel

theorem cardB : Nat.card (cuspsOver {2, 6, 18}) = 8 := by
  have hr := card_upstairs {2, 6, 18} 2 (fiber_ram _ (by decide))
  rw [L72a.card_label_mem] at hr
  rw [hr]
  decide +kernel

instance (P : Finset ℕ) : Finite (cuspsOver P) := by
  unfold cuspsOver
  infer_instance

noncomputable instance (P : Finset ℕ) : Fintype (cuspsOver P) := Fintype.ofFinite _

/-- The points of the curve over a set of labels. -/
def pointsOver (P : Finset ℕ) : Finset XX := by
  classical
  exact Finset.univ.image (fun C : cuspsOver P => ofCusp C.val)

theorem pointsOver_card (P : Finset ℕ) : (pointsOver P).card = Nat.card (cuspsOver P) := by
  classical
  unfold pointsOver
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card]

theorem mem_pointsOver (P : Finset ℕ) (s : SL(2, ℤ)) :
    ofCusp (H.cuspOrbitOfSL2Z s) ∈ pointsOver P ↔ (72 : ℕ).gcd (s 1 0).natAbs ∈ P := by
  classical
  have hl : ((gamma0CuspOrbitEquiv 72 (Subgroup.cuspOrbitMap coverLe
      (H.cuspOrbitOfSL2Z s))).1 : ℕ) = (72 : ℕ).gcd (s 1 0).natAbs := by
    have : Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 72).cuspOrbitOfSL2Z s :=
      Subtype.ext rfl
    rw [this, gamma0CuspOrbitEquiv_cuspOrbitOfSL2Z]
    change Int.gcd (s 1 0) 72 = _
    rw [Int.gcd, Nat.gcd_comm]
    rfl
  constructor
  · intro h
    unfold pointsOver at h
    obtain ⟨C, -, hC⟩ := Finset.mem_image.mp h
    have hC' := ofCusp.inj hC
    rw [← hl, ← hC']
    exact C.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hl ▸ h⟩, Finset.mem_univ _, rfl⟩

theorem not_mem_pointsOver_ofQuotient (P : Finset ℕ) (p) :
    (ofQuotient p : XX) ∉ pointsOver P := by
  classical
  unfold pointsOver
  intro h
  obtain ⟨C, -, hC⟩ := Finset.mem_image.mp h
  cases hC

local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType XX :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The reduced divisor of the points over a set of labels. -/
def divOver (P : Finset ℕ) : Divisor ℂ (MeromorphicFunction XX) :=
  ∑ Q ∈ (pointsOver P).map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint Q

theorem divOver_degree (P : Finset ℕ) : Divisor.degree (divOver P) = Nat.card (cuspsOver P) := by
  classical
  simp [divOver, map_sum, Finset.sum_map, pointsOver_card]

theorem divOver_coeff (P : Finset ℕ) (x : XX) [Decidable (x ∈ pointsOver P)] :
    (divOver P).coeff (MeromorphicFunction.place x) = if x ∈ pointsOver P then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ (pointsOver P).map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ pointsOver P :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [divOver, WeilDivisor.coeff_sum_ofPoint, hm]

/-- The pole divisor A + 3B. -/
def poles : Divisor ℂ (MeromorphicFunction XX) :=
  divOver {1, 3, 9, 4, 12, 36} + 3 • divOver {2, 6, 18}

theorem poles_degree : Divisor.degree poles = 48 := by
  rw [poles, map_add, map_nsmul, divOver_degree, divOver_degree, cardA, cardB]
  norm_num

theorem poles_coeff (x : XX) [Decidable (x ∈ pointsOver {1, 3, 9, 4, 12, 36})]
    [Decidable (x ∈ pointsOver {2, 6, 18})] :
    poles.coeff (MeromorphicFunction.place x) =
      (if x ∈ pointsOver {1, 3, 9, 4, 12, 36} then 1 else 0) +
        3 * (if x ∈ pointsOver {2, 6, 18} then 1 else 0) := by
  rw [poles, WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, divOver_coeff, divOver_coeff]
  push_cast
  ring

theorem poles_nonneg : 0 ≤ poles := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change 0 ≤ poles.coeff (MeromorphicFunction.place x)
  rw [poles_coeff]
  split_ifs <;> norm_num

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : SX) (x : XX) :
    ((-poles.coeff (MeromorphicFunction.place x) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order x (ratio f) := by
  classical
  cases x with
  | ofQuotient p =>
    rw [poles_coeff]
    simp only [not_mem_pointsOver_ofQuotient, ↓reduceIte]
    induction p using Quotient.inductionOn with
    | h τ => simp
  | ofCusp C =>
    obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    have ho := ratio_order_cuspOrbitOfSL2Z f s
    rw [poles_coeff]
    simp only [mem_pointsOver]
    unfold etaDenominatorOrder at ho
    generalize (72 : ℕ).gcd (s 1 0).natAbs = g at ho ⊢
    by_cases hB : g ∈ ({2, 6, 18} : Finset ℕ)
    · have hA : g ∉ ({1, 3, 9, 4, 12, 36} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB ⊢
        omega
      simp only [hB, hA, ↓reduceIte] at ho ⊢
      simpa using ho
    · by_cases hA : g ∈ ({1, 3, 9, 4, 12, 36} : Finset ℕ)
      · simp only [hB, hA, ↓reduceIte] at ho ⊢
        simpa using ho
      · simp only [hB, hA, ↓reduceIte] at ho ⊢
        simpa using ho

/-- Dividing any weight-two cusp form by the denominator gives a function in the Riemann–Roch
space of the degree-48 divisor. -/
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

theorem k_genus : TauCeti.genus ℂ (MeromorphicFunction XX) = 25 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := XX)).trans L72a.genus_H)

/-- **dim S₂(Γ_Δ(72)) ≤ 25.** -/
theorem finrank_SX_le : Module.finrank ℂ SX ≤ 25 := by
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

/-- S₂(Γ_Δ(72)) is finite-dimensional: it injects into a Riemann–Roch space. -/
theorem finiteDimensional_SX : FiniteDimensional ℂ SX := by
  have := finiteDimensional_riemannRochSpace (MeromorphicFunction.isFunctionField (X := XX)) poles
  let r : SX →ₗ[ℂ] riemannRochSpace poles := ratioLinear.codRestrict _ ratio_mem
  exact FiniteDimensional.of_injective r fun f g h ↦ ratioLinear_injective (congrArg Subtype.val h)

end
end Paper60.Row72Hecke.DimX

#print axioms Paper60.Row72Hecke.DimX.finrank_SX_le
