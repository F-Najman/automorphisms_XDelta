import Paper60.OpusBases.T1R4.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound
import Paper60.OpusBases.T1R4.Vendor.CorrectedE2
import Mathlib.NumberTheory.ModularForms.NormTrace

/-! # Table 1 row 4 (`N = 26`, `Δ = {1, 3, 9, 17, 23, 25}`): four cusp forms, the quadric, the cubic

`H = Γ_Δ(26)` has index `84` and `X_Δ(26)` has genus four. With `E'_k = E j t` the weight-one
series of `T1R4.Char` (`26·E₁^{1,φʲ}(tτ)`, `φ` quartic mod `13`), the ten products
`P_k = E'_{pa k} · E'_{pb k}` are `H`-invariant (each factor transforms by the same sign `sgn`), and

  `x_i = (Σₖ cnum_ik P_k + enum_i (E₂(τ) − 2E₂(2τ)))/cden_i`

are weight-two modular forms on `H` (`X`): `x₀, x₁` the echelon basis of `S₂(Γ₀(26))`, `x₂, x₃`
that of `S₂(26, χ₁₃)`. They are cusp forms because their squares are integral combinations of
five cusp eta quotients of weight four (`sq_eq`, `zero_x`; Sturm length 29). The quadric
`x₀² + x₁² = x₂² + x₃²` and the cubic `C` of `T1R4.Data` hold by the Sturm bounds 29 and 43, and the
four forms, the nine products in `pairs` and the fifteen in `triples` are linearly independent. -/

namespace Paper60.OpusBases.T1R4

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Filter Topology
open Paper60.L21 (Q1)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

/-- `Γ_Δ(26)`, Table 1 row 4. -/
abbrev H : Subgroup SL(2, ℤ) := OpusFour.Ramified26.H

abbrev Da : Subgroup (ZMod 26)ˣ := OpusFour.Ramified26.Da

/-- `Γ_Δ(26)` inside `GL₂(ℝ)`. -/
abbrev HG : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

/-! ### The five weight-four eta quotients -/

theorem eta_weight :
    ∀ i : Fin 5, (∑ δ ∈ (26 : ℕ).divisors, etaExponent i δ) = 2 * 4 := by decide +kernel

theorem eta_first_congruence (i : Fin 5) :
    (24 : ℤ) ∣ ∑ δ ∈ (26 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 5, (24 : ℤ) ∣ ∑ δ ∈ (26 : ℕ).divisors, ((26 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 5) (d : ℕ), d ∈ (26 : ℕ).divisors → 0 < etaQuotientOrder 26 (etaExponent i) d := by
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

/-- Representatives of `(ℤ/26)ˣ`. -/
def reps : Fin 12 → ℤ := ![1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25]

private theorem gcd_reps :
    ∀ (j : Fin 12) (δ : ℕ), δ ∈ (26 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 5) (j : Fin 12),
      (∏ δ ∈ (26 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 26)ˣ, ∃ j : Fin 12, ((reps j : ℤ) : ZMod 26) = u := by
  decide +kernel

/-- **The eta quotients have trivial character on `Γ₀(26)`** (weight four). -/
theorem char_top (i : Fin 5) :
    (⊤ : Subgroup (ZMod 26)ˣ) ≤ (etaQuotientChar 26 (etaExponent i) 4 (eta_weight i)
      (eta_first_congruence i) (eta_second_congruence i)).ker := by
  intro u _
  obtain ⟨j, hj⟩ := reps_surj u
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    u hj, zpow_ofNat, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_pow, one_mul, Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i δ)

/-- The five eta quotients as cusp forms of weight four on `Γ_Δ(26)`. -/
def cusp (i : Fin 5) : CuspForm HG 4 :=
  etaQuotientCuspFormGammaDelta 26 Da (etaExponent i) 4 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i)
    (le_top.trans (char_top i))

theorem coe_cusp (i : Fin 5) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 26 (etaExponent i) τ := rfl

/-! ### Widths and Sturm lengths -/

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 26

theorem width_HG : HG.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_HG : (1 : ℝ) ∈ HG.strictPeriods := by
  have h := HG.strictWidthInfty_mem_strictPeriods
  rwa [width_HG] at h

theorem sturm4 : sturmLength HG 4 = 29 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, OpusFour.Ramified26.H_index]
  decide

theorem sturm6 : sturmLength HG 6 = 43 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, OpusFour.Ramified26.H_index]
  decide

/-! ### Coefficients of sums and products (width one) -/

/-- A form whose first `43` coefficients are given by an integer table. -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 43, Q1 F n = (a n : ℂ)

/-- A form whose first `43` coefficients are given by a table in `ℤ[i]`. -/
def TabI (F : ℍ → ℂ) (a : ℕ → ℤ × ℤ) : Prop := ∀ n < 43, Q1 F n = toCi (a n)

section Coefficients

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
include hΓ

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm Γ k₁) (g : ModularForm Γ k₂) (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos hΓ, PowerSeries.coeff_mul]

theorem tabI_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    {a b c : ℕ → ℤ × ℤ} (hf : TabI f a) (hg : TabI g b) (hc : ∀ n < 43, iconv a b n = c n) :
    TabI (f.mul g) c := by
  intro n hn
  rw [Q1_mul hΓ, ← hc n hn, iconv, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [toCi_imul, hf p.1 (by omega), hg p.2 (by omega)]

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 43, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The `n`-th coefficient as a linear functional on `M_k(Γ_Δ(26))`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm HG k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_HG k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm HG k) : cf k n f = Q1 f n := rfl

/-! ### The weight-one series and their products on `Γ₁(26)` -/

/-- `E'_k = E (ej k) (et k)`. -/
def E' : Fin 4 → ModularForm G1 1 :=
  ![E 1 1 (Or.inl rfl), E 1 2 (Or.inr rfl), E 3 1 (Or.inl rfl), E 3 2 (Or.inr rfl)]

theorem tab_E' (k : Fin 4) : TabI (E' k) (gdi (le k)) := by
  intro n hn
  rw [← chk_e k n hn]
  fin_cases k
  · exact coeff_E 1 1 (Or.inl rfl) rfl n
  · exact coeff_E 1 2 (Or.inr rfl) rfl n
  · exact coeff_E 3 1 (Or.inl rfl) rfl n
  · exact coeff_E 3 2 (Or.inr rfl) rfl n

/-- The products `P_k = E'_{pa k} · E'_{pb k}`. -/
def P (k : Fin 10) : ModularForm G1 2 := (E' (pa k)).mul (E' (pb k))

theorem tab_P (k : Fin 10) : TabI (P k) (gdi (lp k)) :=
  tabI_mul one_mem_G1 (tab_E' _) (tab_E' _) (chk_p k)

/-! ### Invariance under `Γ_Δ(26)` -/

/-- Weight-`k` invariance under `H = Γ_Δ(26)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

/-- Weight-one forms that transform under `H` by the sign `sgn`. -/
def IsS (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[(1 : ℤ)] γ = sgn γ • f

theorem isS_E' (k : Fin 4) : IsS ⇑(E' k) := fun γ hγ ↦ by
  rw [SL_slash]
  fin_cases k
  · exact slash_E 1 1 (Or.inl rfl) rfl γ hγ
  · exact slash_E 1 2 (Or.inr rfl) rfl γ hγ
  · exact slash_E 3 1 (Or.inl rfl) rfl γ hγ
  · exact slash_E 3 2 (Or.inr rfl) rfl γ hγ

theorem IsS.mul {f g : ℍ → ℂ} (hf : IsS f) (hg : IsS g) : IsH (1 + 1) (f * g) :=
  fun γ hγ => by
    rw [mul_slash_SL2, hf γ hγ, hg γ hγ, smul_mul_smul_comm, ← sq, sgn_sq, one_smul]

theorem isH_P (k : Fin 10) : IsH 2 ⇑(P k) := (isS_E' (pa k)).mul (isS_E' (pb k))

theorem G1_le_HG : G1 ≤ HG := Subgroup.map_mono (gamma1_le_gammaDelta 26 Da)

instance : G1.IsFiniteRelIndex HG := inferInstance

/-- An `H`-invariant form on `Γ₁(26)` as a form on `Γ_Δ(26)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm HG k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

/-- The products on `Γ_Δ(26)`. -/
def PH (k : Fin 10) : ModularForm HG 2 := toH (P k) (isH_P k)

theorem tab_PH (k : Fin 10) : TabI (PH k) (gdi (lp k)) := tab_P k

/-- `E₂(τ) − 2E₂(2τ)` on `Γ_Δ(26)`. -/
def cE2 : ModularForm HG 2 :=
  ModularForm.restrict (Subgroup.map_mono ((OpusFour.Ramified26.H_le).trans
    (Gamma0_le_Gamma0_of_dvd (by norm_num : 2 ∣ 26)))) (EisensteinSeries.correctedE2 2)

theorem tab_cE2 : Tab cE2 (gdz lcE) := by
  intro n hn
  change (qExpansion 1 ⇑(EisensteinSeries.correctedE2 2)).coeff n = _
  rw [EisensteinSeries.qExpansion_coeff_correctedE2, ← chk_cE n hn]
  split_ifs <;> push_cast <;> ring

/-! ### The four coordinates -/

/-- `x_i = (Σₖ cnum_ik P_k + enum_i (E₂ − 2E₂(2τ)))/cden_i`. -/
def X (i : Fin 4) : ModularForm HG 2 :=
  ∑ k, (toCi (cnum i k) / cden i) • PH k + ((enum i : ℂ) / cden i) • cE2

theorem cden_ne (i : Fin 4) : (cden i : ℂ) ≠ 0 := by
  fin_cases i <;> norm_num [cden]

theorem tab_X (i : Fin 4) : Tab (X i) (jx i) := by
  intro n hn
  rw [← cf_apply, X, map_add, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul, cf_apply]
  rw [tab_cE2 n hn]
  have hP (k : Fin 10) : Q1 ⇑(PH k) n = toCi (gdi (lp k) n) := tab_PH k n hn
  simp only [hP]
  have he := congrArg toCi (chk_x i n hn)
  rw [map_add, map_sum, toCi_int, toCi_int] at he
  simp only [toCi_imul] at he
  push_cast at he
  have hc := cden_ne i
  have key : ∑ k, toCi (cnum i k) / (cden i : ℂ) * toCi (gdi (lp k) n) +
      (enum i : ℂ) / (cden i : ℂ) * (gdz lcE n : ℂ) =
      (∑ k, toCi (cnum i k) * toCi (gdi (lp k) n) + (enum i : ℂ) * (gdz lcE n : ℂ)) /
        (cden i : ℂ) := by
    rw [add_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  rw [key, he, mul_div_cancel_left₀ _ hc]

/-! ### Cuspidality through the squares -/

/-- The integral combination `Σⱼ sqc_ij ηⱼ` of cusp eta quotients. -/
def sqCusp (i : Fin 4) : CuspForm HG 4 := ∑ j, (sqc i j : ℂ) • cusp j

theorem tab_cusp (j : Fin 5) (n : ℕ) (hn : n < 29) :
    Q1 ⇑(CuspForm.toModularFormₗ (cusp j)) n = (etaJet j n : ℂ) := by
  change Q1 (fun τ : ℍ ↦ etaQuotient 26 (etaExponent j) τ) n = _
  simp only [Q1]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 26 (etaExponent j) _ (eta_order_infinity j),
    PowerSeries.coeff_map,
    show etaEulerSeries 26 (etaExponent j) (etaOrder j) = etaSeries j from rfl,
    etaJet_coeff j n (by omega)]
  rfl

/-- **`x_i² = Σⱼ sqc_ij ηⱼ`** (Sturm bound 29 in weight four). -/
theorem sq_eq (i : Fin 4) : (X i).mul (X i) = CuspForm.toModularFormₗ (sqCusp i) := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  change n < sturmLength HG 4 at hn
  rw [sturm4] at hn
  rw [width_HG]
  change cf 4 n ((X i).mul (X i)) = cf 4 n (CuspForm.toModularFormₗ (sqCusp i))
  rw [cf_apply, tab_mul one_mem_HG (tab_X i) (tab_X i) n (by omega), sqCusp, map_sum,
    map_sum]
  simp only [map_smul, smul_eq_mul, cf_apply]
  simp only [tab_cusp _ n hn]
  have h := congrArg (Int.cast : ℤ → ℂ) (sq_check i ⟨n, hn⟩)
  push_cast at h
  exact h

theorem tendsto_zero_of_pow {α : Type*} {l : Filter α} {f : α → ℂ} (n : ℕ)
    (h : Tendsto (fun x => f x ^ n) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ n) (pow_pos hε n)] with x hx
  rw [dist_zero_right] at hx ⊢
  rw [norm_pow] at hx
  exact lt_of_pow_lt_pow_left₀ n hε.le hx

/-- `x_i|₂s → 0` at `i∞` for every `s ∈ SL₂(ℤ)`. -/
theorem zero_x (i : Fin 4) (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑(X i) ∣[(2 : ℤ)] s) := by
  have h4 := CuspFormClass.zero_at_infty_slash (sqCusp i) s
  have hm : ⇑(sqCusp i) ∣[(4 : ℤ)] s = (⇑(X i) ∣[(2 : ℤ)] s) ^ 2 := by
    have e : ⇑(sqCusp i) = ⇑(X i) * ⇑(X i) := by
      rw [show ⇑(sqCusp i) = ⇑(CuspForm.toModularFormₗ (sqCusp i)) from rfl, ← sq_eq i]
      rfl
    rw [e, show (4 : ℤ) = 2 + 2 from rfl, mul_slash_SL2, sq]
  rw [hm] at h4
  exact tendsto_zero_of_pow 2 h4

/-- A modular form on `Γ_Δ(26)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf (f : ModularForm HG 2) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] s)) :
    CuspForm HG 2 where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

/-- **The four cusp forms** `x₀, …, x₃` on `Γ_Δ(26)`. -/
def x (i : Fin 4) : CuspForm HG 2 := cuspOf (X i) (zero_x i)

theorem x_apply (i : Fin 4) (τ : ℍ) : x i τ = X i τ := rfl

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : ModularForm HG 2 := CuspForm.toModularFormₗ (x j)

theorem tab_Y' (j : Fin 4) : Tab (Y' j) (jx j) := tab_X j

/-- `x₃ = q² + …` is not zero. -/
theorem x3_ne : x 3 ≠ 0 := by
  intro h
  have e := tab_Y' 3 2 (by norm_num)
  have h0 : Y' 3 = 0 := by rw [Y', h, map_zero]
  rw [h0, ← cf_apply, map_zero] at e
  have : jx 3 2 = 1 := by decide
  rw [this] at e
  norm_num at e

theorem tab2 (a b : Fin 4) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  (tab_mul one_mem_HG (tab_Y' a) (tab_Y' b)).congr fun n ↦ jq_check a b n

theorem tab3 (a b c : Fin 4) : Tab (((Y' a).mul (Y' b)).mul (Y' c)) (cubeJet a b c) :=
  tab_mul one_mem_HG (tab2 a b) (tab_Y' c)

/-! ### The quadric and the cubic -/

def quadForm : ModularForm HG 4 :=
  (Y' 0).mul (Y' 0) + (Y' 1).mul (Y' 1) - (Y' 2).mul (Y' 2) - (Y' 3).mul (Y' 3)

theorem quadForm_eq_zero : quadForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_HG]
  change cf 4 n quadForm = cf 4 n 0
  have h (a b : Fin 4) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n (by omega)
  simp only [quadForm, map_add, map_sub, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check ⟨n, by omega⟩)
  push_cast at hz
  linear_combination hz

/-- The cubic monomial `x_a x_b x_c` as a weight-six form. -/
abbrev m3 (a b c : Fin 4) : ModularForm HG 6 := ((Y' a).mul (Y' b)).mul (Y' c)

def cubicForm : ModularForm HG 6 :=
  m3 0 0 0 + m3 1 1 1 - m3 0 2 2 + (2 : ℂ) • m3 1 2 2 - (2 : ℂ) • m3 0 2 3 + (2 : ℂ) • m3 1 2 3 +
    (2 : ℂ) • m3 0 3 3 - m3 1 3 3

theorem cubicForm_eq_zero : cubicForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_HG]
  change cf 6 n cubicForm = cf 6 n 0
  have h (a b c : Fin 4) : cf 6 n (m3 a b c) = (cubeJet a b c n : ℂ) := tab3 a b c n hn
  simp only [cubicForm, map_add, map_sub, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (cubic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The canonical quadric**, pointwise on `ℍ`: `x₀² + x₁² − x₂² − x₃² = 0`. -/
theorem x_quad (τ : ℍ) : x 0 τ ^ 2 + x 1 τ ^ 2 - x 2 τ ^ 2 - x 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm HG 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
    zero_apply] at h
  have v (a b : Fin 4) : ((Y' a).mul (Y' b)) τ = x a τ * x b τ := rfl
  simp only [v] at h
  linear_combination h

/-- **The canonical cubic**, pointwise on `ℍ`. -/
theorem x_cubic (τ : ℍ) :
    x 0 τ ^ 3 + x 1 τ ^ 3 - x 0 τ * x 2 τ ^ 2 + 2 * x 1 τ * x 2 τ ^ 2 -
      2 * x 0 τ * x 2 τ * x 3 τ + 2 * x 1 τ * x 2 τ * x 3 τ + 2 * x 0 τ * x 3 τ ^ 2 -
      x 1 τ * x 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm HG 6 ↦ F τ) cubicForm_eq_zero
  simp only [cubicForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v (a b c : Fin 4) : m3 a b c τ = x a τ * x b τ * x c τ := rfl
  simp only [v] at h
  linear_combination h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm HG k) (s : ι → ℕ) (V W : ι → ι → ℤ) {D : ℤ} (hD : D ≠ 0)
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
  independent_of_samples Y' secSample (fun j t ↦ jx j (secSample t)) secInv (by norm_num)
    (fun j t ↦ tab_Y' j _ (secSample_lt t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 9 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by norm_num)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by exact_mod_cast prodVal_check j t))
    prodCheck

theorem cubic_independent :
    LinearIndependent ℂ (fun a : Fin 15 ↦
      ((Y' (triples a).1).mul (Y' (triples a).2.1)).mul (Y' (triples a).2.2)) :=
  independent_of_samples _ cubSample cubVal cubInv (by norm_num)
    (fun j t ↦ (tab3 _ _ _ _ (cubSample_lt t)).trans (by exact_mod_cast cubVal_check j t))
    cubCheck

end

end Paper60.OpusBases.T1R4

#print axioms Paper60.OpusBases.T1R4.sq_eq
#print axioms Paper60.OpusBases.T1R4.x
#print axioms Paper60.OpusBases.T1R4.x3_ne
#print axioms Paper60.OpusBases.T1R4.x_quad
#print axioms Paper60.OpusBases.T1R4.x_cubic
#print axioms Paper60.OpusBases.T1R4.sections_independent
#print axioms Paper60.OpusBases.T1R4.products_independent
#print axioms Paper60.OpusBases.T1R4.cubic_independent
