import Paper60.NextCountsWork.L21Checks
import Mathlib.NumberTheory.ModularForms.Derivative

/-! # The forms `A = 1764 g₁`, `B = 1764 g₀` and the Wronskian `W = B·DA - A·DB`

All are built on `Γ₁(21)` from the weight-one series `E j t`; we record their first `113`
`q`-expansion coefficients (through the kernel-checked tables) and their invariance under
`Γ_Δ(21)`. -/

namespace Paper60.L21

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup Filter Function
open UpperHalfPlane hiding I
open TauCeti Data
open scoped MatrixGroups ModularForm Topology Manifold Real

noncomputable section

local notation "𝕢" => Function.Periodic.qParam

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 21

instance : Fact (IsCusp OnePoint.infty G1) := ⟨G1.isCusp_of_mem_strictPeriods one_pos one_mem_G1⟩

/-- The `n`-th `q`-coefficient (width one). -/
abbrev Q1 (F : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 F).coeff n

theorem Q1_add {k : ℤ} (f g : ModularForm G1 k) (n : ℕ) : Q1 ⇑(f + g) n = Q1 f n + Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_G1, map_add]

theorem Q1_sub {k : ℤ} (f g : ModularForm G1 k) (n : ℕ) : Q1 ⇑(f - g) n = Q1 f n - Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_G1, map_sub]

theorem Q1_smul {k : ℤ} (c : ℂ) (f : ModularForm G1 k) (n : ℕ) : Q1 ⇑(c • f) n = c * Q1 f n := by
  simp only [Q1]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G1, PowerSeries.coeff_smul,
    smul_eq_mul]

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm G1 k₁) (g : ModularForm G1 k₂) (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G1, PowerSeries.coeff_mul]

/-- A form whose first `N` coefficients are given by a table. -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ × ℤ) (N : ℕ) : Prop := ∀ n < N, Q1 F n = toC (a n)

theorem Tab.conv {F G : ℍ → ℂ} {a b : ℕ → ℤ × ℤ} {N : ℕ} (hF : Tab F a N) (hG : Tab G b N)
    (n : ℕ) (hn : n < N) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 F p.1 * Q1 G p.2 = toC (wconv a b n) := by
  rw [wconv, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [toC_wmul, hF p.1 (by omega), hG p.2 (by omega)]

theorem Tab.mul {k₁ k₂ : ℤ} {f : ModularForm G1 k₁} {g : ModularForm G1 k₂}
    {a b c : ℕ → ℤ × ℤ} {N : ℕ} (hf : Tab f a N) (hg : Tab g b N)
    (hc : ∀ n < N, wconv a b n = c n) : Tab (f.mul g) c N := by
  intro n hn
  rw [Q1_mul, hf.conv hg n hn, hc n hn]

theorem Tab.mono {F : ℍ → ℂ} {a b : ℕ → ℤ × ℤ} {N : ℕ} (hF : Tab F a N)
    (h : ∀ n < N, a n = b n) : Tab F b N := fun n hn => by rw [hF n hn, h n hn]

/-! ### The six weight-one series -/

def E11 : ModularForm G1 1 := E 1 1 (Or.inl rfl)
def E13 : ModularForm G1 1 := E 1 3 (Or.inr rfl)
def E31 : ModularForm G1 1 := E 3 1 (Or.inl rfl)
def E33 : ModularForm G1 1 := E 3 3 (Or.inr rfl)
def E51 : ModularForm G1 1 := E 5 1 (Or.inl rfl)
def E53 : ModularForm G1 1 := E 5 3 (Or.inr rfl)

theorem tab_E (j t : ℕ) (ht : t = 1 ∨ t = 3) (hj : j % 2 = 1) (hj6 : j % 6 ≠ 0)
    (l : List (ℤ × ℤ)) (hl : ∀ n < 113, tabE j t n = gd l n) : Tab (E j t ht) (gd l) 113 :=
  fun n hn => by rw [Q1, coeff_E j t ht hj hj6 n, hl n hn]

theorem tab_E11 : Tab E11 (gd le11) 113 := tab_E 1 1 _ rfl (by decide) _ chk_e11
theorem tab_E13 : Tab E13 (gd le13) 113 := tab_E 1 3 _ rfl (by decide) _ chk_e13
theorem tab_E31 : Tab E31 (gd le31) 113 := tab_E 3 1 _ rfl (by decide) _ chk_e31
theorem tab_E33 : Tab E33 (gd le33) 113 := tab_E 3 3 _ rfl (by decide) _ chk_e33
theorem tab_E51 : Tab E51 (gd le51) 113 := tab_E 5 1 _ rfl (by decide) _ chk_e51
theorem tab_E53 : Tab E53 (gd le53) 113 := tab_E 5 3 _ rfl (by decide) _ chk_e53

/-! ### `A` and `B` -/

def A1 : ModularForm G1 2 :=
  toC (5, 4) • E11.mul E11 + toC (30, 45) • E11.mul E13 + toC (-9, -45) • E13.mul E13 +
    toC (4, -4) • E31.mul E51 + toC (0, -12) • E31.mul E53

def B1 : ModularForm G1 2 :=
  toC (21, 21) • E11.mul E53 + toC (0, -21) • E13.mul E51 + toC (-12, 0) • E31.mul E33

theorem tab_A1 : Tab A1 (gd lA) 113 := by
  intro n hn
  rw [← chk_A n hn, A1]
  simp only [Q1_add, Q1_smul, Q1_mul]
  rw [tab_E11.conv tab_E11 n hn, tab_E11.conv tab_E13 n hn, tab_E13.conv tab_E13 n hn,
    tab_E31.conv tab_E51 n hn, tab_E31.conv tab_E53 n hn]
  simp only [combA, map_add, toC_wmul]

theorem tab_B1 : Tab B1 (gd lB) 113 := by
  intro n hn
  rw [← chk_B n hn, B1]
  simp only [Q1_add, Q1_smul, Q1_mul]
  rw [tab_E11.conv tab_E53 n hn, tab_E13.conv tab_E51 n hn, tab_E31.conv tab_E33 n hn]
  simp only [combB, map_add, toC_wmul]

/-! ### The normalized derivative on `q`-expansions -/

section Deriv

variable {f : ℍ → ℂ}

private lemma hasSum_deriv_series (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * (2 * π * I * m / ((1 : ℝ) : ℂ) * 𝕢 1 z ^ m))
      (deriv (fun w : ℂ ↦ ∑' m : ℕ, (qExpansion 1 f).coeff m * 𝕢 1 w ^ m) z) := by
  set ε := z.im / 2
  have hε : 0 < ε := half_pos hz
  have hU : IsOpen {w : ℂ | ε < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | ε < w.im} := half_lt_self hz
  have hr : Real.exp (-2 * π * ε / 1) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) one_pos)
  have hu := (hasSum_qExpansion_of_norm_lt one_pos hfper hfhol hfbdd
    (q := (Real.exp (-2 * π * ε / 1) : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      using hr)).summable.norm
  simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hu
  have hdiff (m : ℕ) : DifferentiableOn ℂ
      (fun w : ℂ ↦ (qExpansion 1 f).coeff m * 𝕢 1 w ^ m) {w : ℂ | ε < w.im} :=
    ((Periodic.differentiable_qParam.pow m).const_mul _).differentiableOn
  have hle (m : ℕ) (w : ℂ) (hw : w ∈ {w : ℂ | ε < w.im}) :
      ‖(qExpansion 1 f).coeff m * 𝕢 1 w ^ m‖ ≤
        ‖(qExpansion 1 f).coeff m‖ * Real.exp (-2 * π * ε / 1) ^ m := by
    rw [norm_mul, norm_pow]
    gcongr
    exact ((Periodic.norm_qParam_lt_iff one_pos ε w).mpr hw).le
  convert hasSum_deriv_of_summable_norm hu hdiff hU hle hzU using 2 with m
  have hpow : HasDerivAt (fun w ↦ 𝕢 1 w ^ m) (2 * π * I * m / ((1 : ℝ) : ℂ) * 𝕢 1 z ^ m) z := by
    convert (TauCeti.Periodic.hasDerivAt_qParam 1 z).pow m using 1
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  exact ((hpow.const_mul _).deriv).symm

theorem hasSum_D (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ ((m : ℂ) * (qExpansion 1 f).coeff m) • 𝕢 1 τ ^ m)
      (Derivative.normalizedDerivOfComplex f τ) := by
  have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ ∑' m : ℕ, (qExpansion 1 f).coeff m * 𝕢 1 w ^ m := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have h := (hasSum_qExpansion one_pos hfper hfhol hfbdd ⟨w, hw⟩).tsum_eq
    simp only [smul_eq_mul] at h
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw, ← h]
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq]
  have h2 : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  convert (hasSum_deriv_series hfper hfhol hfbdd τ.im_pos).mul_left (2 * π * I)⁻¹ using 2 with m
  rw [smul_eq_mul]
  field_simp
  push_cast
  ring

theorem periodic_D (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    Periodic (Derivative.normalizedDerivOfComplex f ∘ ofComplex) 1 := by
  have hfun : Derivative.normalizedDerivOfComplex f =
      fun τ : ℍ ↦ ∑' m : ℕ, ((m : ℂ) * (qExpansion 1 f).coeff m) * 𝕢 1 τ ^ m := by
    funext τ
    simpa [smul_eq_mul] using (hasSum_D hfper hfhol hfbdd τ).tsum_eq.symm
  rw [hfun]
  have hp := (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 1)).comp
    (fun q : ℂ ↦ ∑' m : ℕ, ((m : ℂ) * (qExpansion 1 f).coeff m) * q ^ m)
  rw [Complex.ofReal_one] at hp
  simpa only [comp_def] using hp

theorem analyticAt_D (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    AnalyticAt ℂ (cuspFunction 1 (Derivative.normalizedDerivOfComplex f)) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_D hfper hfhol hfbdd)
    (Derivative.normalizedDerivOfComplex_mdifferentiable hfhol)
    (Derivative.isBoundedAtImInfty_normalizedDerivOfComplex hfhol hfbdd)

theorem coeff_D (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (m : ℕ) :
    Q1 (Derivative.normalizedDerivOfComplex f) m = (m : ℂ) * Q1 f m :=
  (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos (analyticAt_D hfper hfhol hfbdd)
    (hasSum_D hfper hfhol hfbdd) m).symm

end Deriv

section MF

variable {k : ℤ} (f : ModularForm G1 k)

theorem mf_per : Periodic (⇑f ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_G1

theorem mf_bdd : IsBoundedAtImInfty f := ModularFormClass.bdd_at_infty f

theorem mf_an : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_G1

theorem an_mul {F G : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hG : AnalyticAt ℂ (cuspFunction 1 G) 0) : AnalyticAt ℂ (cuspFunction 1 (F * G)) 0 := by
  rw [cuspFunction_mul hF.continuousAt hG.continuousAt]
  exact hF.mul hG

end MF

/-! ### The Wronskian -/

theorem G1_le : G1 ≤ 𝒮ℒ := Subgroup.map_le_range _ _

def W1 : ModularForm G1 6 :=
  B1.mul (Derivative.serreDerivativeMF 2 A1 G1_le) -
    A1.mul (Derivative.serreDerivativeMF 2 B1 G1_le)

theorem coe_W1 : ⇑W1 = ⇑B1 * Derivative.normalizedDerivOfComplex ⇑A1 -
    ⇑A1 * Derivative.normalizedDerivOfComplex ⇑B1 := by
  funext τ
  change B1 τ * Derivative.serreDerivative ((2 : ℤ) : ℂ) A1 τ -
    A1 τ * Derivative.serreDerivative ((2 : ℤ) : ℂ) B1 τ = _
  simp only [Derivative.serreDerivative_apply, Pi.sub_apply, Pi.mul_apply]
  ring

theorem tab_W1 : Tab W1 (gd lW) 113 := by
  intro n hn
  have hA := mf_per A1
  have hB := mf_per B1
  have hDA := analyticAt_D hA (ModularFormClass.holo A1) (mf_bdd A1)
  have hDB := analyticAt_D hB (ModularFormClass.holo B1) (mf_bdd B1)
  have hdA : Tab (Derivative.normalizedDerivOfComplex ⇑A1) (gd lDA) 113 := by
    intro m hm
    rw [coeff_D hA (ModularFormClass.holo A1) (mf_bdd A1), tab_A1 m hm, ← chk_DA m hm, wder,
      toC_apply, toC_apply]
    push_cast
    ring
  have hdB : Tab (Derivative.normalizedDerivOfComplex ⇑B1) (gd lDB) 113 := by
    intro m hm
    rw [coeff_D hB (ModularFormClass.holo B1) (mf_bdd B1), tab_B1 m hm, ← chk_DB m hm, wder,
      toC_apply, toC_apply]
    push_cast
    ring
  rw [Q1, coe_W1, qExpansion_sub (an_mul (mf_an B1) hDA) (an_mul (mf_an A1) hDB),
    qExpansion_mul (mf_an B1) hDA, qExpansion_mul (mf_an A1) hDB, map_sub,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [tab_B1.conv hdA n hn, tab_A1.conv hdB n hn, ← chk_W n hn, combW, map_sub]

end

end Paper60.L21

#print axioms Paper60.L21.tab_W1
