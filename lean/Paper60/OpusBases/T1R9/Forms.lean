import Paper60.OpusBases.T1R9.RankData
import Paper60.OpusBases.T1R9.Theta
import Paper60.Exceptional37Work.Cover
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-! # Table 1 row 9 (`N = 31`, `Δ = ⟨26⟩`): six cusp forms and the six quadrics

`H = Γ_Δ(31)` has index `160` and `X_Δ(31)` has genus six. With the theta series `θ₁`, `θ₂` of
`x² + xy + 8y²` and `2x² + xy + 4y²` (`T1R9.Theta`) and the weight-one Eisenstein series
`E j = 62·E₁^{1,φʲ}` (`T1R9.Char`), the six products

  `P_m = g · h_m`, `g = θ₁ − θ₂`, `h = (g, θ₁, E 7, E 9, E 1, E 3)`,

are

* **cusp forms**: `g` vanishes at every cusp (`zero_g`), and constant terms are multiplicative;
* **`H`-invariant**: under `γ ∈ Γ₀(31)` with lower-right entry `d`, `θᵢ` is multiplied by the
  Legendre symbol `(d/31)` and `E j` by `φʲ(d)`; the products `(d/31)²` and `(d/31) φʲ(d)` are
  `1` for `d ∈ Δ = {1, 5, 6, 25, 26, 30}` (`prod_check`).

The coordinates `x_i = Σ_m (cnum_im/cden_i) P_m` (the echelon basis of `S₂(Γ_Δ(31))`) have
integral coefficient tables `jx i`; the six quadrics of `T1R9.GeoData` hold by the weight-four
Sturm bound `54` (`x_quad`). The six forms and the fifteen products in `pairs` are linearly
independent. -/

namespace Paper60.OpusBases.T1R9

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Filter Topology ModularGroup
open Paper60.L21 (Q1)
open Paper60.OpusBases.T1R3 (Z5 toC5 mul5 toC5_mul5 toC5_add toC5_zero)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators Matrix

noncomputable section

set_option maxRecDepth 100000

/-- `Γ_Δ(31)`, Table 1 row 9. -/
abbrev H : Subgroup SL(2, ℤ) := OpusFour.Table1Mask.T1Row9.H

abbrev Da : Subgroup (ZMod 31)ˣ := OpusFour.Table1Mask.T1Row9.Da

theorem H_le : H ≤ Gamma0 31 := gammaDelta_le_gamma0 31 Da

theorem H_index : H.index = 160 := by
  have hrel : H.relIndex (Gamma0 31) = 5 := by
    rw [Subgroup.relIndex, Level37.gammaDelta_subgroupOf 31 Da,
      Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 31) from
        Gamma0Map_toHomUnits_surjective (N := 31)),
      OpusFour.Table1Mask.T1Row9.Da_index]
  rw [← Subgroup.relIndex_mul_index H_le, hrel, OpusFour.Table1Mask.T1Row9.gamma0_index]

/-- `Γ_Δ(31)` inside `GL₂(ℝ)`. -/
abbrev HG : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem width_HG : HG.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_HG : (1 : ℝ) ∈ HG.strictPeriods := by
  have h := HG.strictWidthInfty_mem_strictPeriods
  rwa [width_HG] at h

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 31

theorem sturm4 : sturmLength HG 4 = 54 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

/-- A form whose first `54` coefficients are given by an integer table. -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 54, Q1 F n = (a n : ℂ)

/-- A form whose first `54` coefficients are given by a table in `ℤ[ζ₅]`. -/
def TabZ (F : ℍ → ℂ) (a : ℕ → Z5) : Prop := ∀ n < 54, Q1 F n = toC5 (a n)

section Coefficients

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
include hΓ

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm Γ k₁) (g : ModularForm Γ k₂) (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos hΓ, PowerSeries.coeff_mul]

theorem tabZ_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    {a b c : ℕ → Z5} (hf : TabZ f a) (hg : TabZ g b) (hc : ∀ n < 54, zconv a b n = c n) :
    TabZ (f.mul g) c := by
  intro n hn
  rw [Q1_mul hΓ, ← hc n hn, zconv, toC5_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [toC5_mul5, hf p.1 (by omega), hg p.2 (by omega)]

theorem tab_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂} {a b : ℕ → ℤ}
    (hf : Tab f a) (hg : Tab g b) : Tab (f.mul g) (conv a b) := by
  intro n hn
  rw [Q1_mul hΓ, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

end Coefficients

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 54, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The `n`-th coefficient as a linear functional on `M_k(Γ_Δ(31))`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm HG k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_HG k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm HG k) : cf k n f = Q1 f n := rfl

/-! ### The binary theta series -/

/-- `x² + xy + 8y²`. -/
def bg1 : BinGram where
  G := !![2, 1; 1, 16]
  symm := by decide
  even := by decide
  H := !![16, -1; -1, 2]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_fin_two]
  U := !![1, 1 / 2; 0, 1]
  D := ![2, 31 / 2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl

/-- `2x² + xy + 4y²`. -/
def bg2 : BinGram where
  G := !![4, 1; 1, 8]
  symm := by decide
  even := by decide
  H := !![8, -1; -1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_fin_two]
  U := !![1, 1 / 4; 0, 1]
  D := ![4, 31 / 4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl

/-- Integer points in a box with `vᵀ G v = 2n`. -/
def cntBox (G : Matrix (Fin 2) (Fin 2) ℤ) (B0 B1 : ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc (-(B0 : ℤ)) B0 ×ˢ Finset.Icc (-(B1 : ℤ)) B1).filter
    (fun p => G 0 0 * p.1 ^ 2 + 2 * G 0 1 * p.1 * p.2 + G 1 1 * p.2 ^ 2 = 2 * n)).card

theorem card_bin (G : Matrix (Fin 2) (Fin 2) ℤ) (hs : G 1 0 = G 0 1) (B0 B1 n : ℕ)
    (hbox : ∀ x y : ℤ, G 0 0 * x ^ 2 + 2 * G 0 1 * x * y + G 1 1 * y ^ 2 = 2 * n →
      |x| ≤ B0 ∧ |y| ≤ B1) :
    Nat.card {v : Fin 2 → ℤ // v ⬝ᵥ (G *ᵥ v) = 2 * n} = cntBox G B0 B1 n := by
  classical
  have hq (v : Fin 2 → ℤ) : v ⬝ᵥ (G *ᵥ v) =
      G 0 0 * v 0 ^ 2 + 2 * G 0 1 * v 0 * v 1 + G 1 1 * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs]
    ring
  rw [cntBox, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (p := fun v : Fin 2 → ℤ => v ⬝ᵥ (G *ᵥ v) = 2 * n)
    (q := fun p : ℤ × ℤ => G 0 0 * p.1 ^ 2 + 2 * G 0 1 * p.1 * p.2 + G 1 1 * p.2 ^ 2 = 2 * n)
    (finTwoArrowEquiv ℤ) fun v => ?_).trans (Equiv.subtypeEquivRight fun p => ?_)
  · rw [hq]; rfl
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro h
      obtain ⟨h0, h1⟩ := hbox p.1 p.2 h
      rw [abs_le] at h0 h1
      exact ⟨⟨h0, h1⟩, h⟩
    · exact fun h => h.2

theorem box1 : ∀ x y : ℤ, ∀ n : ℕ, n < 54 → 2 * x ^ 2 + 2 * 1 * x * y + 16 * y ^ 2 = 2 * (n : ℤ) →
    |x| ≤ 7 ∧ |y| ≤ 2 := by
  intro x y n hn h
  have hn' : (n : ℤ) ≤ 53 := by omega
  have hx : x ^ 2 ≤ 54 := by nlinarith [sq_nonneg (x + 16 * y)]
  have hy : y ^ 2 ≤ 6 := by nlinarith [sq_nonneg (2 * x + y)]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem box2 : ∀ x y : ℤ, ∀ n : ℕ, n < 54 → 4 * x ^ 2 + 2 * 1 * x * y + 8 * y ^ 2 = 2 * (n : ℤ) →
    |x| ≤ 5 ∧ |y| ≤ 3 := by
  intro x y n hn h
  have hn' : (n : ℤ) ≤ 53 := by omega
  have hx : x ^ 2 ≤ 27 := by nlinarith [sq_nonneg (x + 8 * y)]
  have hy : y ^ 2 ≤ 13 := by nlinarith [sq_nonneg (4 * x + y)]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem cnt1 : ∀ n < 54, (cntBox !![2, 1; 1, 16] 7 2 n : ℤ) = gdi rt1 n := by decide +kernel

theorem cnt2 : ∀ n < 54, (cntBox !![4, 1; 1, 8] 5 3 n : ℤ) = gdi rt2 n := by decide +kernel

/-- `θ₁` on `Γ₁(31)`. -/
abbrev T1 : ModularForm G1 1 := bg1.thetaForm

/-- `θ₂` on `Γ₁(31)`. -/
abbrev T2 : ModularForm G1 1 := bg2.thetaForm

theorem tab_T1 : Tab T1 (gdi rt1) := by
  intro n hn
  rw [Q1, bg1.coeff_thetaForm, card_bin _ rfl 7 2 n (fun x y h => box1 x y n hn (by simpa [bg1] using h))]
  exact_mod_cast cnt1 n hn

theorem tab_T2 : Tab T2 (gdi rt2) := by
  intro n hn
  rw [Q1, bg2.coeff_thetaForm, card_bin _ rfl 5 3 n (fun x y h => box2 x y n hn (by simpa [bg2] using h))]
  exact_mod_cast cnt2 n hn

/-- `g = θ₁ − θ₂`. -/
def gF : ModularForm G1 1 := T1 - T2

/-! ### `g` vanishes at every cusp -/

theorem slash_S_sub_zero :
    IsZeroAtImInfty ((⇑T1 - ⇑T2) ∣[(1 : ℤ)] S) := by
  let _ : MeasurableSpace (bg1.lattice.RealModelSpace bg1.isPosDef) := borel _
  have _ : BorelSpace (bg1.lattice.RealModelSpace bg1.isPosDef) := ⟨rfl⟩
  let _ : MeasurableSpace (bg2.lattice.RealModelSpace bg2.isPosDef) := borel _
  have _ : BorelSpace (bg2.lattice.RealModelSpace bg2.isPosDef) := ⟨rfl⟩
  have e₁ := ZLattice.thetaSeries_slash_S (bg1.lattice.realModel bg1.isPosDef) (k := 1)
    bg1.finrank_realModelSpace
  have e₂ := ZLattice.thetaSeries_slash_S (bg2.lattice.realModel bg2.isPosDef) (k := 1)
    bg2.finrank_realModelSpace
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at e₁ e₂
  rw [SlashAction.sub_slash, bg1.coe_thetaForm, bg2.coe_thetaForm, e₁, e₂,
    bg1.covolume_realModel, bg2.covolume_realModel, ← smul_sub]
  have h := (SectionSeven.Brandt.isZeroAtImInfty_thetaSeries_sub
    (ZLattice.dual (bg1.lattice.realModel bg1.isPosDef))
    (ZLattice.dual (bg2.lattice.realModel bg2.isPosDef))).const_smul
    ((-Complex.I) ^ 1 * ((Real.sqrt 31 : ℝ) : ℂ)⁻¹)
  rw [smul_zero] at h
  exact h

theorem slash_sub_Gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) :
    (⇑T1 - ⇑T2) ∣[(1 : ℤ)] γ = (jacobiSym (γ 1 1) 31 : ℂ) • (⇑T1 - ⇑T2) := by
  rw [SlashAction.sub_slash, bg1.slash_theta γ hγ, bg2.slash_theta γ hγ, smul_sub]

/-- **`g` vanishes at every cusp.** -/
theorem zero_g (γ : SL(2, ℤ)) : IsZeroAtImInfty (⇑gF ∣[(1 : ℤ)] γ) := by
  have hF : ⇑gF = ⇑T1 - ⇑T2 := by rw [gF, FunLike.coe_sub]
  rw [hF]
  by_cases hγ : γ ∈ Gamma0 31
  · rw [slash_sub_Gamma0 γ hγ]
    have h := SectionSeven.Brandt.isZeroAtImInfty_thetaSeries_sub
      (bg1.lattice.realModel bg1.isPosDef) (bg2.lattice.realModel bg2.isPosDef)
    rw [← bg1.coe_thetaForm, ← bg2.coe_thetaForm] at h
    have h' := h.const_smul (jacobiSym (γ 1 1) 31 : ℂ)
    rwa [smul_zero] at h'
  · obtain ⟨g, hg, j, rfl⟩ :=
      SectionSeven.Brandt.exists_Gamma0_mul_S_mul_T_zpow (by norm_num) γ hγ
    rw [SlashAction.slash_mul, SlashAction.slash_mul, slash_sub_Gamma0 g hg,
      ModularForm.SL_smul_slash, ModularForm.SL_smul_slash]
    have hT : IsZeroAtImInfty (((⇑T1 - ⇑T2) ∣[(1 : ℤ)] S) ∣[(1 : ℤ)] (T ^ j)) := by
      rw [ModularForm.SL_slash]
      apply IsZeroAtImInfty.slash
      · change ((((T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) = 0
        rw [ModularGroup.coe_T_zpow]
        simp
      · exact slash_S_sub_zero
    have h' := hT.const_smul (jacobiSym (g 1 1) 31 : ℂ)
    rwa [smul_zero] at h'

/-- **All constant terms of `g` vanish.** -/
theorem ct_g (γ : SL(2, ℤ)) : constantTermAt γ gF = 0 := by
  have h1 := tendsto_translate_constantTermAt γ gF
  have h2 : Tendsto (translate gF (mapGL ℝ γ)) atImInfty (𝓝 0) := by
    have h := zero_g γ
    rw [ModularForm.SL_slash] at h
    rw [coe_translate]
    exact h
  exact tendsto_nhds_unique h1 h2

end

end Paper60.OpusBases.T1R9
