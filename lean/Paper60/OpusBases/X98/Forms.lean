import Paper60.OpusBases.X98.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(98): seven weight-two cusp forms and the ten canonical quadrics

* The six eta quotients `e₀, …, e₅` of `X98.Data` are weight-two cusp forms on `Γ₀(98)` with
  trivial character (`cusp`).
* The four products `E₁², E₁E₇, E₇², A₁₄A₂₅` of the weight-one series of `X98.Eis` have trivial
  character on `Γ₀(98)` (`isH_P`), so `F = (−E₁² + 8E₁E₇ − 7E₇² − 392A₁₄A₂₅)/588` is a weight-two
  modular form on `Γ₀(98)`; its coefficients are those of the newform `f = 49a` (`tab_F`).
* `F` is a cusp form: `F² = F·Gη + Cη` (Sturm length 57 in weight four, index 168) with `Gη` a
  combination of the `eᵢ` and `Cη` one of the products `eᵢeⱼ`; at every cusp `Gη` and `Cη` vanish
  and `F` is bounded, so `F²`, hence `F`, vanishes (`zero_F`).
* The coordinates `y_j = Σᵢ YC j i · eᵢ + YF j · F` satisfy the ten quadrics `QZ k` of `X98.QData`
  (`y_quad`); the seven forms and the eighteen products in `pairs` are linearly independent. -/

namespace Paper60.OpusBases.X98

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Filter Topology
open Paper60.L21 (Q1 toC toC_apply toC_wmul)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 98 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 98 := by
  change gammaDelta 98 ⊤ = Gamma0 98
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-! ### The six eta quotients -/

theorem eta_weight :
    ∀ i : Fin 6, (∑ δ ∈ (98 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 6) :
    (24 : ℤ) ∣ ∑ δ ∈ (98 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 6, (24 : ℤ) ∣ ∑ δ ∈ (98 : ℕ).divisors, ((98 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 6) (d : ℕ), d ∈ (98 : ℕ).divisors → 0 < etaQuotientOrder 98 (etaExponent i) d := by
  decide +kernel

private theorem kroneckerSym_zpow_reduce {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

/-- Representatives of `(ℤ/98)ˣ`. -/
def reps : Fin 42 → ℤ :=
  ![1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57,
    59, 61, 65, 67, 69, 71, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97]

private theorem gcd_reps :
    ∀ (j : Fin 42) (δ : ℕ), δ ∈ (98 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem gcd_neg_one : ∀ j : Fin 42, (-1 : ℤ).gcd (reps j) = 1 := by decide +kernel

private theorem product_all :
    ∀ (i : Fin 6) (j : Fin 42),
      (∏ δ ∈ (98 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 98)ˣ, ∃ j : Fin 42, ((reps j : ℤ) : ZMod 98) = u := by
  decide +kernel

/-- **The eta quotients have trivial character on `Γ₀(98)`.** -/
theorem char_top (i : Fin 6) :
    (⊤ : Subgroup (ZMod 98)ˣ) ≤ (etaQuotientChar 98 (etaExponent i) 2 (eta_weight i)
      (eta_first_congruence i) (eta_second_congruence i)).ker := by
  intro u _
  obtain ⟨j, hj⟩ := reps_surj u
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    u hj, zpow_ofNat, sq_intCast_kroneckerSym_eq_one (gcd_neg_one j), one_mul, Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i δ)

/-- The six eta quotients as cusp forms of weight two on `Γ₀(98)`. -/
def cusp (i : Fin 6) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 98 ⊤ (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i) (char_top i)

theorem coe_cusp (i : Fin 6) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 98 (etaExponent i) τ := rfl

/-! ### Widths and Sturm lengths -/

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 168 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 98)
  rw [show (98 : ℕ).primeFactors = {2, 7} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 57 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 98

/-! ### Coefficient tables -/

/-- A form whose first `57` coefficients are given by an integer table. -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 57, Q1 F n = (a n : ℂ)

/-- A form whose first `57` coefficients are given by a table in `ℤ[ω]`. -/
def TabW (F : ℍ → ℂ) (a : ℕ → ℤ × ℤ) : Prop := ∀ n < 57, Q1 F n = toC (a n)

section Coefficients

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
include hΓ

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm Γ k₁) (g : ModularForm Γ k₂) (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos hΓ, PowerSeries.coeff_mul]

theorem tabW_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    {a b c : ℕ → ℤ × ℤ} (hf : TabW f a) (hg : TabW g b) (hc : ∀ n < 57, wconv a b n = c n) :
    TabW (f.mul g) c := by
  intro n hn
  rw [Q1_mul hΓ, ← hc n hn, wconv, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [toC_wmul, hf p.1 (by omega), hg p.2 (by omega)]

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 57, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The `n`-th coefficient as a linear functional on `M_k(Γ₀(98))`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm G k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm G k) : cf k n f = Q1 f n := rfl

/-- The eta quotients as modular forms. -/
abbrev ηM (i : Fin 6) : ModularForm G 2 := CuspForm.toModularFormₗ (cusp i)

theorem tab_cusp (i : Fin 6) : Tab (ηM i) (je i) := by
  intro n hn
  change Q1 (fun τ : ℍ ↦ etaQuotient 98 (etaExponent i) τ) n = _
  simp only [Q1]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 98 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 98 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega), je_check i ⟨n, hn⟩]
  rfl

/-! ### The weight-one series and their products on `Γ₁(98)` -/

abbrev E1 : ModularForm G1 1 := E 1 (Or.inl rfl)
abbrev E7 : ModularForm G1 1 := E 7 (Or.inr rfl)
abbrev A14 : ModularForm G1 1 := A 1 4
abbrev A25 : ModularForm G1 1 := A 2 5

theorem tab_E1 : TabW E1 (gd lE1) := fun n hn ↦ (coeff_E 1 _ n).trans (by rw [chk_E1 n hn])
theorem tab_E7 : TabW E7 (gd lE7) := fun n hn ↦ (coeff_E 7 _ n).trans (by rw [chk_E7 n hn])
theorem tab_A14 : TabW A14 (gd lA) := fun n hn ↦
  (coeff_A 1 4 (by decide) (by decide) (by decide) n).trans (by rw [chk_A n hn])
theorem tab_A25 : TabW A25 (gd lB) := fun n hn ↦
  (coeff_A 2 5 (by decide) (by decide) (by decide) n).trans (by rw [chk_B n hn])

/-- The four products. -/
def P0 : ModularForm G1 2 := E1.mul E1
def P1 : ModularForm G1 2 := E1.mul E7
def P2 : ModularForm G1 2 := E7.mul E7
def P3 : ModularForm G1 2 := A14.mul A25

theorem tab_P0 : TabW P0 (gd lP0) := tabW_mul one_mem_G1 tab_E1 tab_E1 chk_P0
theorem tab_P1 : TabW P1 (gd lP1) := tabW_mul one_mem_G1 tab_E1 tab_E7 chk_P1
theorem tab_P2 : TabW P2 (gd lP2) := tabW_mul one_mem_G1 tab_E7 tab_E7 chk_P2
theorem tab_P3 : TabW P3 (gd lP3) := tabW_mul one_mem_G1 tab_A14 tab_A25 chk_P3

/-! ### Invariance under `Γ₀(98)` -/

/-- Weight-`k` invariance under `Γ₀(98)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

theorem mem_gamma0 {γ : SL(2, ℤ)} (h : γ ∈ H) : γ ∈ Gamma0 98 := full_level ▸ h

theorem isH_mul {f g : ℍ → ℂ} (c c' : SL(2, ℤ) → ℂ)
    (hf : ∀ γ ∈ Gamma0 98, f ∣[(1 : ℤ)] γ = c γ • f)
    (hg : ∀ γ ∈ Gamma0 98, g ∣[(1 : ℤ)] γ = c' γ • g)
    (hc : ∀ γ ∈ Gamma0 98, c γ * c' γ = 1) : IsH (1 + 1) (f * g) := fun γ hγ ↦ by
  have h0 := mem_gamma0 hγ
  rw [mul_slash_SL2, hf γ h0, hg γ h0, smul_mul_smul_comm, hc γ h0, one_smul]

theorem slashE (t : ℕ) (ht : t = 1 ∨ t = 7) :
    ∀ γ ∈ Gamma0 98, ⇑(E t ht) ∣[(1 : ℤ)] γ = (L21.χ ^ 3) (d7 γ) • ⇑(E t ht) := by
  intro γ hγ
  rw [SL_slash]
  exact slash_E t ht γ hγ

theorem slashA (a b : ℕ) :
    ∀ γ ∈ Gamma0 98, ⇑(A a b) ∣[(1 : ℤ)] γ = ((L21.χ ^ a) (d7 γ) * (L21.χ ^ b) (d7 γ)) • ⇑(A a b) := by
  intro γ hγ
  rw [SL_slash]
  exact slash_A a b γ hγ

theorem isH_P0 : IsH 2 ⇑P0 := isH_mul _ _ (slashE 1 _) (slashE 1 _) char_EE
theorem isH_P1 : IsH 2 ⇑P1 := isH_mul _ _ (slashE 1 _) (slashE 7 _) char_EE
theorem isH_P2 : IsH 2 ⇑P2 := isH_mul _ _ (slashE 7 _) (slashE 7 _) char_EE
theorem isH_P3 : IsH 2 ⇑P3 := isH_mul _ _ (slashA 1 4) (slashA 2 5) char_AB

theorem G1_le_G : G1 ≤ G := Subgroup.map_mono (gamma1_le_gammaDelta 98 ⊤)

instance : G1.IsFiniteRelIndex G := inferInstance

/-- A `Γ₀(98)`-invariant form on `Γ₁(98)` as a form on `Γ₀(98)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm G k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

/-- `F = (−E₁² + 8E₁E₇ − 7E₇² − 392A₁₄A₂₅)/588 = 49a`. -/
def F : ModularForm G 2 :=
  (1 / 588 : ℂ) • (-toH P0 isH_P0 + (8 : ℂ) • toH P1 isH_P1 - (7 : ℂ) • toH P2 isH_P2 -
    (392 : ℂ) • toH P3 isH_P3)

theorem tab_F : Tab F jF := by
  intro n hn
  rw [← cf_apply, F]
  simp only [map_smul, map_sub, map_add, map_neg, smul_eq_mul, cf_apply]
  change 1 / 588 * (-Q1 P0 n + 8 * Q1 P1 n - 7 * Q1 P2 n - 392 * Q1 P3 n) = _
  rw [tab_P0 n hn, tab_P1 n hn, tab_P2 n hn, tab_P3 n hn]
  have h := congrArg toC (chk_F n hn)
  simp only [map_add, map_sub, map_neg, toC_apply, Prod.smul_fst, Prod.smul_snd] at h ⊢
  simp only [nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linear_combination (1 / 588 : ℂ) * h

/-! ### Cuspidality of `F` -/

theorem tendsto_zero_of_pow {α : Type*} {l : Filter α} {f : α → ℂ} (n : ℕ)
    (h : Tendsto (fun x => f x ^ n) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ n) (pow_pos hε n)] with x hx
  rw [dist_zero_right] at hx ⊢
  rw [norm_pow] at hx
  exact lt_of_pow_lt_pow_left₀ n hε.le hx

theorem zero_mul_bdd {f g : ℍ → ℂ} (hf : IsZeroAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsZeroAtImInfty (f * g) := by
  have hb := (Asymptotics.isBigO_one_iff ℝ).mp hg
  exact Filter.Tendsto.zero_mul_isBoundedUnder_le hf hb

/-- A modular form on `Γ₀(98)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf {k : ℤ} (f : ModularForm G k) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[k] s)) :
    CuspForm G k where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

theorem coe_cuspOf {k : ℤ} (f : ModularForm G k) (h) : ⇑(cuspOf f h) = ⇑f := rfl

theorem zero_prod (i j : Fin 6) (s : SL(2, ℤ)) :
    IsZeroAtImInfty (⇑((ηM i).mul (ηM j)) ∣[(2 + 2 : ℤ)] s) := by
  rw [ModularForm.coe_mul, mul_slash_SL2]
  exact zero_mul_bdd (CuspFormClass.zero_at_infty_slash (cusp i) s)
    (CuspFormClass.zero_at_infty_slash (cusp j) s).isBoundedAtImInfty

/-- The product `eᵢeⱼ` as a cusp form of weight four. -/
def pc (i j : Fin 6) : CuspForm G (2 + 2) := cuspOf ((ηM i).mul (ηM j)) (zero_prod i j)

/-- `Gη = Σ GA_i eᵢ`. -/
def Gη : CuspForm G 2 := ∑ i, (GA i : ℂ) • cusp i

/-- `Cη = Σ CB_ij eᵢeⱼ`. -/
def Cη : CuspForm G (2 + 2) :=
  (-49 : ℂ) • pc 0 0 + (-28 : ℂ) • pc 0 1 + (14 : ℂ) • pc 0 2 + (6 : ℂ) • pc 0 3 +
    (7 : ℂ) • pc 0 4 + (28 : ℂ) • pc 0 5 + (-6 : ℂ) • pc 1 1 + (1 : ℂ) • pc 1 3 +
    (2 : ℂ) • pc 1 4 + (19 : ℂ) • pc 1 5 + (4 : ℂ) • pc 2 3

theorem tab_G : Tab (CuspForm.toModularFormₗ Gη) jG := by
  intro n hn
  have hc (i : Fin 6) : cf 2 n (ηM i) = (je i n : ℂ) := tab_cusp i n hn
  rw [← cf_apply, Gη]
  simp only [map_sum, map_smul, smul_eq_mul, hc, jG]
  push_cast
  rfl

theorem tab_C : Tab (CuspForm.toModularFormₗ Cη) jC := by
  intro n hn
  have h (i j : Fin 6) :
      cf (2 + 2) n (CuspForm.toModularFormₗ (pc i j)) = (conv (je i) (je j) n : ℂ) :=
    tab_mul one_mem_G (tab_cusp i) (tab_cusp j) n hn
  change cf (2 + 2) n (CuspForm.toModularFormₗ Cη) = _
  rw [Cη]
  simp only [map_add, map_smul, smul_eq_mul, h, jC]
  push_cast
  ring

/-- A weight-four form whose first 57 coefficients vanish is zero (Sturm bound). -/
theorem eq_zero_of_coeff {X : ModularForm G 4} (h : ∀ n < 57, cf 4 n X = 0) : X = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n X = cf 4 n 0
  rw [h n hn, map_zero]

/-- **`F² = F·Gη + Cη`.** -/
theorem sq_eq : F.mul F = F.mul (CuspForm.toModularFormₗ Gη) + CuspForm.toModularFormₗ Cη := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff (X := (F.mul F - (F.mul (CuspForm.toModularFormₗ Gη) +
    CuspForm.toModularFormₗ Cη) : ModularForm G (2 + 2))) ?_
  intro n hn
  have h1 : cf 4 n (F.mul F) = (conv jF jF n : ℂ) := tab_mul one_mem_G tab_F tab_F n hn
  have h2 : cf 4 n (F.mul (CuspForm.toModularFormₗ Gη)) = (conv jF jG n : ℂ) :=
    tab_mul one_mem_G tab_F tab_G n hn
  have h3 : cf 4 n (CuspForm.toModularFormₗ Cη) = (jC n : ℂ) := tab_C n hn
  rw [map_sub, map_add, h1, h2, h3]
  have h := congrArg (Int.cast : ℤ → ℂ) (sq_check ⟨n, hn⟩)
  push_cast at h
  rw [h]
  ring

/-- **`F` vanishes at every cusp.** -/
theorem zero_F (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑F ∣[(2 : ℤ)] s) := by
  set u : ℍ → ℂ := ⇑F ∣[(2 : ℤ)] s
  set v : ℍ → ℂ := ⇑Gη ∣[(2 : ℤ)] s
  set w : ℍ → ℂ := ⇑Cη ∣[(2 + 2 : ℤ)] s
  have hfun : (⇑F * ⇑F : ℍ → ℂ) = ⇑F * ⇑Gη + ⇑Cη := by
    funext τ
    have := congrArg (fun X : ModularForm G (2 + 2) ↦ X τ) sq_eq
    simp only [ModularForm.coe_add, Pi.add_apply, ModularForm.coe_mul, Pi.mul_apply] at this
    exact this
  have hsq : u ^ 2 = u * v + w := by
    have e := congrArg (fun f : ℍ → ℂ ↦ f ∣[(2 + 2 : ℤ)] s) hfun
    simp only [SlashAction.add_slash] at e
    have e1 : (⇑F * ⇑F : ℍ → ℂ) ∣[(2 + 2 : ℤ)] s = u * u := mul_slash_SL2 _ _ _ _ _
    have e2 : (⇑F * ⇑Gη : ℍ → ℂ) ∣[(2 + 2 : ℤ)] s = u * v := mul_slash_SL2 _ _ _ _ _
    rw [sq, ← e1, e, e2]
  have hv : IsZeroAtImInfty v := CuspFormClass.zero_at_infty_slash Gη s
  have hw : IsZeroAtImInfty w := CuspFormClass.zero_at_infty_slash Cη s
  have hu : IsBoundedAtImInfty u := ModularFormClass.bdd_at_infty_slash F s
  have h3 : IsZeroAtImInfty (v * u + w) := (zero_mul_bdd hv hu).add hw
  have h2 : IsZeroAtImInfty (u ^ 2) := by
    rw [hsq, mul_comm]
    exact h3
  exact tendsto_zero_of_pow 2 h2

/-- `F = 49a` as a cusp form on `Γ₀(98)`. -/
def Fc : CuspForm G 2 := cuspOf F zero_F

/-! ### The coordinates and the quadrics -/

/-- `y_j = Σᵢ YC j i · eᵢ + YF j · F`. -/
def y (j : Fin 7) : CuspForm G 2 := ∑ i, (YC j i : ℂ) • cusp i + (YF j : ℂ) • Fc

/-- The coordinates as modular forms. -/
abbrev Y' (j : Fin 7) : ModularForm G 2 := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 7) : Tab (Y' j) (jy j) := by
  intro n hn
  have hc (i : Fin 6) : cf 2 n (ηM i) = (je i n : ℂ) := tab_cusp i n hn
  have hF : cf 2 n (CuspForm.toModularFormₗ Fc) = (jF n : ℂ) := tab_F n hn
  rw [← cf_apply]
  change cf 2 n (CuspForm.toModularFormₗ (∑ i, (YC j i : ℂ) • cusp i + (YF j : ℂ) • Fc)) = _
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hc, hF]
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  exact he

theorem tab2 (a b : Fin 7) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  (tab_mul one_mem_G (tab_y a) (tab_y b)).congr fun n ↦ jq_check a b n

/-- Evaluation at `τ` as a linear functional on weight-four forms. -/
def ev (τ : ℍ) : ModularForm G 4 →ₗ[ℂ] ℂ :=
  { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }

/-- The `k`-th quadric as a weight-four form. -/
def quadForm (k : Fin 10) : ModularForm G 4 := ∑ a, ∑ b, (QZ k a b : ℂ) • (Y' a).mul (Y' b)

theorem quadForm_eq_zero (k : Fin 10) : quadForm k = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm, map_sum, map_smul, smul_eq_mul, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check k ⟨n, hn⟩)
  push_cast at hz
  exact hz

/-- **The ten quadrics**, pointwise on `ℍ`. -/
theorem y_quad (k : Fin 10) (τ : ℍ) : ∑ a, ∑ b, (QZ k a b : ℂ) * (y a τ * y b τ) = 0 := by
  have h := congrArg (ev τ) (quadForm_eq_zero k)
  simp only [quadForm, map_sum, map_smul, smul_eq_mul, map_zero] at h
  exact h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm G k) (s : ι → ℕ) (V W : ι → ι → ℤ) {D : ℤ} (hD : D ≠ 0)
    (hv : ∀ j t, Q1 (m j) (s t) = (V j t : ℂ))
    (hw : ∀ i j, ∑ t, V i t * W t j = if i = j then D else 0) : LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have hc (t : ι) : ∑ j, c j * (V j t : ℂ) = 0 := by
    have e := congrArg (cf k (s t)) h
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, cf_apply, hv] at e
    exact e
  have hi (j : ι) : ∑ t, (V j t : ℂ) * (W t i : ℂ) = if j = i then (D : ℂ) else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (hw j i)
    push_cast at e
    rw [e]
  have hzero : (∑ t, (∑ j, c j * (V j t : ℂ)) * (W t i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hD)

theorem sections_independent : LinearIndependent ℂ Y' :=
  independent_of_samples Y' secSample secVal secInv (by norm_num)
    (fun j t ↦ (tab_y j _ (secSample_lt t)).trans (by exact_mod_cast secVal_check j t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 18 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by norm_num)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by exact_mod_cast prodVal_check j t))
    prodCheck

/-- `y₆ = 64q + …` is not zero. -/
theorem y6_ne : y 6 ≠ 0 := by
  intro h
  have h1 := tab_y 6 1 (by norm_num)
  have h0 : Q1 (Y' 6) 1 = 0 := by
    change Q1 ⇑(CuspForm.toModularFormₗ (y 6)) 1 = 0
    rw [h, map_zero]
    simp [Q1, qExpansion_zero]
  rw [h0] at h1
  have : jy 6 1 = 64 := by decide
  rw [this] at h1
  norm_num at h1

end

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.zero_F
#print axioms Paper60.OpusBases.X98.y_quad
#print axioms Paper60.OpusBases.X98.sections_independent
#print axioms Paper60.OpusBases.X98.products_independent
#print axioms Paper60.OpusBases.X98.y6_ne
