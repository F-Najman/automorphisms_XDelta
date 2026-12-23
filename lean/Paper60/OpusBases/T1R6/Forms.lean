import Paper60.OpusBases.T1R6.RankData
import Paper60.OpusBases.T1R6.Eis
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # Table 1 row 6 (`N = 28`, `Δ = {±1, ±13}`): four weight-two forms, the quadric and the cubic

`H = Γ_Δ(28)` has index `144` and `X_Δ(28)` has genus four. With `ω = (−1 + √−3)/2`, `χ` the
character mod `7` with `χ(3) = 1 + ω`, and `E j t = 14 E₁^{1,χʲ}(tτ)`:

* `X0 = η₁η₂η₇η₁₄ + η₂η₄η₁₄η₂₈`, `X1 = η₂η₄η₁₄η₂₈` (eta quotients on `Γ₀(28)`, trivial character);
* `X2 = g = C·(E₅₁ + 2(1+ω)E₅₄)/196`, `X3 = ḡ = C·(E₁₁ − 2ωE₁₄)/196`, `C = E₃₁ − 3E₃₂ + 2E₃₄`.
  Each weight-one factor transforms under `γ ∈ H` by the sign `sgn γ` (`slash_E`), so the products
  are `H`-invariant (`isH_g1`, `isH_g2`).

All four are modular forms on `HG = Γ_Δ(28)`; the relations

  `X2·X3 = X0² + 3·X1²`,   `X0³ − 9·X0·X1² + (1+3ω)·X2³ − (2+3ω)·X3³ = 0`

hold on `ℍ` by the Sturm bounds `49` and `73` (`X_quad`, `X_cubic`; `−(2+3ω) = 1 + 3ω̄`), and the
coefficient samples of `T1R6.RankData` show that the four forms and the nine products in `pairs`
are linearly independent. -/

namespace Paper60.OpusBases.T1R6

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev D : Subgroup (ZMod 28)ˣ := NearHurwitzWork.L28.D28

/-- `Γ_Δ(28)` inside `GL₂(ℝ)`. -/
abbrev HG : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

/-! ### The two eta quotients -/

theorem eta_weight :
    ∀ i : Fin 2, (∑ δ ∈ (28 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 2) :
    (24 : ℤ) ∣ ∑ δ ∈ (28 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 2, (24 : ℤ) ∣ ∑ δ ∈ (28 : ℕ).divisors, ((28 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 2) (d : ℕ), d ∈ (28 : ℕ).divisors → 0 < etaQuotientOrder 28 (etaExponent i) d := by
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

/-- Representatives of `(ℤ/28)ˣ`. -/
def reps : Fin 12 → ℤ := ![1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27]

private theorem gcd_reps :
    ∀ (j : Fin 12) (δ : ℕ), δ ∈ (28 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 2) (j : Fin 12),
      (∏ δ ∈ (28 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 28)ˣ, ∃ j : Fin 12, ((reps j : ℤ) : ZMod 28) = u := by
  decide +kernel

/-- **The two eta quotients have trivial character on `Γ₀(28)`.** -/
theorem char_top (i : Fin 2) :
    (⊤ : Subgroup (ZMod 28)ˣ) ≤ (etaQuotientChar 28 (etaExponent i) 2 (eta_weight i)
      (eta_first_congruence i) (eta_second_congruence i)).ker := by
  intro u _
  obtain ⟨j, hj⟩ := reps_surj u
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    u hj, zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul,
    Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i δ)

/-- `cusp 0 = η₁η₂η₇η₁₄`, `cusp 1 = η₂η₄η₁₄η₂₈` as cusp forms on `Γ_Δ(28)`. -/
def cusp (i : Fin 2) : CuspForm HG 2 :=
  etaQuotientCuspFormGammaDelta 28 D (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i)
    (le_top.trans (char_top i))

theorem coe_cusp (i : Fin 2) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 28 (etaExponent i) τ := rfl

theorem cusp_ne_zero (i : Fin 2) (τ : ℍ) : cusp i τ ≠ 0 :=
  etaQuotient_ne_zero 28 (etaExponent i) τ.im_pos

/-! ### Widths and Sturm lengths -/

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 28

theorem width_HG : HG.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_HG : (1 : ℝ) ∈ HG.strictPeriods := by
  have h := HG.strictWidthInfty_mem_strictPeriods
  rwa [width_HG] at h

theorem sturm4 : sturmLength HG 4 = 49 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, NearHurwitzWork.L28.H_index]
  decide

theorem sturm6 : sturmLength HG 6 = 73 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, NearHurwitzWork.L28.H_index]
  decide

/-! ### Coefficients of sums and products (width one) -/

section Coefficients

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
include hΓ

omit [Γ.HasDetOne] in
theorem Q1_add {k : ℤ} (f g : ModularForm Γ k) (n : ℕ) : Q1 ⇑(f + g) n = Q1 f n + Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓ, map_add]

omit [Γ.HasDetOne] in
theorem Q1_sub {k : ℤ} (f g : ModularForm Γ k) (n : ℕ) : Q1 ⇑(f - g) n = Q1 f n - Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hΓ, map_sub]

theorem Q1_smul {k : ℤ} (c : ℂ) (f : ModularForm Γ k) (n : ℕ) : Q1 ⇑(c • f) n = c * Q1 f n := by
  simp only [Q1]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul,
    smul_eq_mul]

theorem Q1_zero {k : ℤ} (f : ModularForm Γ k) (n : ℕ) : Q1 ⇑(0 : ModularForm Γ k) n = 0 := by
  have := Q1_smul hΓ (0 : ℂ) f n
  rw [zero_smul, zero_mul] at this
  exact this

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm Γ k₁) (g : ModularForm Γ k₂)
    (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos hΓ, PowerSeries.coeff_mul]

theorem tab_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    {a b c : ℕ → ℤ × ℤ} {N : ℕ} (hf : Tab f a N) (hg : Tab g b N)
    (hc : ∀ n < N, wconv a b n = c n) : Tab (f.mul g) c N := by
  intro n hn
  rw [Q1_mul hΓ, hf.conv hg n hn, hc n hn]

end Coefficients

theorem toC_int (a : ℤ) : toC (a, 0) = a := by simp [toC_apply]

/-! ### The weight-one series and `g`, `ḡ` on `Γ₁(28)` -/

def E11 : ModularForm G1 1 := E 1 1 (Or.inl rfl)
def E14 : ModularForm G1 1 := E 1 4 (Or.inr (Or.inr rfl))
def E31 : ModularForm G1 1 := E 3 1 (Or.inl rfl)
def E32 : ModularForm G1 1 := E 3 2 (Or.inr (Or.inl rfl))
def E34 : ModularForm G1 1 := E 3 4 (Or.inr (Or.inr rfl))
def E51 : ModularForm G1 1 := E 5 1 (Or.inl rfl)
def E54 : ModularForm G1 1 := E 5 4 (Or.inr (Or.inr rfl))

theorem tab_E (j t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 4) (hj : j % 2 = 1) (hj6 : j % 6 ≠ 0)
    (l : List (ℤ × ℤ)) (hl : ∀ n < 73, tabE j t n = gd l n) : Tab (E j t ht) (gd l) 73 :=
  fun n hn => by rw [Q1, coeff_E j t ht hj hj6 n, hl n hn]

theorem tab_E11 : Tab E11 (gd le11) 73 := tab_E 1 1 _ rfl (by decide) _ chk_e11
theorem tab_E14 : Tab E14 (gd le14) 73 := tab_E 1 4 _ rfl (by decide) _ chk_e14
theorem tab_E31 : Tab E31 (gd le31) 73 := tab_E 3 1 _ rfl (by decide) _ chk_e31
theorem tab_E32 : Tab E32 (gd le32) 73 := tab_E 3 2 _ rfl (by decide) _ chk_e32
theorem tab_E34 : Tab E34 (gd le34) 73 := tab_E 3 4 _ rfl (by decide) _ chk_e34
theorem tab_E51 : Tab E51 (gd le51) 73 := tab_E 5 1 _ rfl (by decide) _ chk_e51
theorem tab_E54 : Tab E54 (gd le54) 73 := tab_E 5 4 _ rfl (by decide) _ chk_e54

/-- `C = E₃₁ − 3E₃₂ + 2E₃₄ = 7(B₁ − 3B₂ + 2B₄)`, `B_t = 2E₁^{1,χ³}(tτ)`. -/
def Cn : ModularForm G1 1 := E31 + toC (-3, 0) • E32 + toC (2, 0) • E34

/-- `G₁ = E₅₁ + 2(1+ω)E₅₄`. -/
def G1n : ModularForm G1 1 := E51 + toC (2, 2) • E54

/-- `G₂ = E₁₁ − 2ωE₁₄`. -/
def G2n : ModularForm G1 1 := E11 + toC (0, -2) • E14

theorem tab_Cn : Tab Cn (gd lC) 73 := by
  intro n hn
  rw [← chk_C n hn, Cn]
  simp only [Q1_add one_mem_G1, Q1_smul one_mem_G1]
  rw [tab_E31 n hn, tab_E32 n hn, tab_E34 n hn]
  simp only [map_add, toC_wmul]

theorem tab_G1n : Tab G1n (gd lG1) 73 := by
  intro n hn
  rw [← chk_G1 n hn, G1n]
  simp only [Q1_add one_mem_G1, Q1_smul one_mem_G1]
  rw [tab_E51 n hn, tab_E54 n hn]
  simp only [map_add, toC_wmul]

theorem tab_G2n : Tab G2n (gd lG2) 73 := by
  intro n hn
  rw [← chk_G2 n hn, G2n]
  simp only [Q1_add one_mem_G1, Q1_smul one_mem_G1]
  rw [tab_E11 n hn, tab_E14 n hn]
  simp only [map_add, toC_wmul]

/-- `g = C·G₁/196 = q − (1+ω)q³ + 3ωq⁵ − …`, in `S₂(28, χ²)`. -/
def g1 : ModularForm G1 2 := (196 : ℂ)⁻¹ • Cn.mul G1n

/-- `ḡ = C·G₂/196 = q + ωq³ − 3(1+ω)q⁵ + …`, in `S₂(28, χ̄²)`. -/
def g2 : ModularForm G1 2 := (196 : ℂ)⁻¹ • Cn.mul G2n

theorem tab_g1 : Tab g1 (gd lg) 73 := by
  intro n hn
  rw [g1, Q1_smul one_mem_G1, Q1_mul one_mem_G1, tab_Cn.conv tab_G1n n hn, chk_g n hn, toC_wmul,
    toC_int]
  push_cast
  rw [inv_mul_cancel_left₀ (by norm_num)]

theorem tab_g2 : Tab g2 (gd lgb) 73 := by
  intro n hn
  rw [g2, Q1_smul one_mem_G1, Q1_mul one_mem_G1, tab_Cn.conv tab_G2n n hn, chk_gb n hn, toC_wmul,
    toC_int]
  push_cast
  rw [inv_mul_cancel_left₀ (by norm_num)]

/-! ### Invariance under `Γ_Δ(28)` -/

/-- Weight-`k` invariance under `H = Γ_Δ(28)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

/-- Weight-one forms that transform under `H` by the sign `sgn`. -/
def IsS (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[(1 : ℤ)] γ = sgn γ • f

theorem IsH.smul {k : ℤ} (c : ℂ) {f : ℍ → ℂ} (hf : IsH k f) : IsH k (c • f) :=
  fun γ hγ => by rw [SL_smul_slash, hf γ hγ]

theorem isS_E (j t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 4) (hj : j % 2 = 1) : IsS ⇑(E j t ht) :=
  fun γ hγ => by
    rw [SL_slash]
    exact slash_E j t ht hj γ hγ

theorem IsS.add {f g : ℍ → ℂ} (hf : IsS f) (hg : IsS g) : IsS (f + g) :=
  fun γ hγ => by rw [SlashAction.add_slash, hf γ hγ, hg γ hγ, smul_add]

theorem IsS.smul (c : ℂ) {f : ℍ → ℂ} (hf : IsS f) : IsS (c • f) :=
  fun γ hγ => by rw [SL_smul_slash, hf γ hγ, smul_comm]

theorem IsS.mul {f g : ℍ → ℂ} (hf : IsS f) (hg : IsS g) : IsH (1 + 1) (f * g) :=
  fun γ hγ => by
    rw [mul_slash_SL2, hf γ hγ, hg γ hγ, smul_mul_smul_comm, ← sq, sgn_sq, one_smul]

theorem isS_Cn : IsS ⇑Cn :=
  (((isS_E 3 1 (Or.inl rfl) rfl).add ((isS_E 3 2 (Or.inr (Or.inl rfl)) rfl).smul _)).add
    ((isS_E 3 4 (Or.inr (Or.inr rfl)) rfl).smul _) :)

theorem isS_G1n : IsS ⇑G1n :=
  ((isS_E 5 1 (Or.inl rfl) rfl).add ((isS_E 5 4 (Or.inr (Or.inr rfl)) rfl).smul _) :)

theorem isS_G2n : IsS ⇑G2n :=
  ((isS_E 1 1 (Or.inl rfl) rfl).add ((isS_E 1 4 (Or.inr (Or.inr rfl)) rfl).smul _) :)

theorem isH_g1 : IsH 2 ⇑g1 := ((isS_Cn.mul isS_G1n).smul _ :)

theorem isH_g2 : IsH 2 ⇑g2 := ((isS_Cn.mul isS_G2n).smul _ :)

/-! ### The four forms on `Γ_Δ(28)` -/

theorem G1_le_HG : G1 ≤ HG := Subgroup.map_mono (gamma1_le_gammaDelta 28 D)

instance : G1.IsFiniteRelIndex HG := inferInstance

/-- An `H`-invariant form on `Γ₁(28)` as a form on `Γ_Δ(28)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm HG k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

theorem coe_toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ⇑(toH f hf) = ⇑f := rfl

/-- The eta quotients as modular forms. -/
abbrev M (i : Fin 2) : ModularForm HG 2 := CuspForm.toModularFormₗ (cusp i)

theorem tab_M (i : Fin 2) (n : ℕ) (hn : n < 73) : Q1 ⇑(M i) n = (etaJet i n : ℂ) := by
  change Q1 (fun τ : ℍ ↦ etaQuotient 28 (etaExponent i) τ) n = _
  simp only [Q1]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 28 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 28 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega)]
  rfl

/-- `x₀ = η₁η₂η₇η₁₄ + η₂η₄η₁₄η₂₈ = q − 2q³ + q⁷ + q⁹ + …`. -/
def X0 : ModularForm HG 2 := M 0 + M 1

/-- `x₁ = η₂η₄η₁₄η₂₈ = q² − q⁴ − 2q⁶ + q⁸ + …`. -/
def X1 : ModularForm HG 2 := M 1

/-- `x₂ = g`. -/
def X2 : ModularForm HG 2 := toH g1 isH_g1

/-- `x₃ = ḡ`. -/
def X3 : ModularForm HG 2 := toH g2 isH_g2

theorem tab_X0 : Tab X0 (gd lx0) 73 := by
  intro n hn
  rw [← chk_x0 n hn, X0, Q1_add one_mem_HG, tab_M 0 n hn, tab_M 1 n hn, toC_int]
  push_cast
  rfl

theorem tab_X1 : Tab X1 (gd lx1) 73 := by
  intro n hn
  rw [← chk_x1 n hn, X1, tab_M 1 n hn, toC_int]

theorem tab_X2 : Tab X2 (gd lg) 73 := tab_g1

theorem tab_X3 : Tab X3 (gd lgb) 73 := tab_g2

/-- The four forms `x₀, x₁, x₂ = g, x₃ = ḡ`. -/
def X' : Fin 4 → ModularForm HG 2 := ![X0, X1, X2, X3]

theorem tab_X (j : Fin 4) : Tab (X' j) (jx j) 73 := by
  fin_cases j
  · exact tab_X0
  · exact tab_X1
  · exact tab_X2
  · exact tab_X3

/-! ### The quadric and the cubic -/

/-- `x₂x₃ − (x₀² + 3x₁²)`. -/
def quadForm : ModularForm HG 4 := X2.mul X3 - (X0.mul X0 + toC (3, 0) • X1.mul X1)

theorem quadForm_eq_zero : quadForm = 0 := by
  have t00 : Tab (X0.mul X0) (gd l00) 73 := tab_mul one_mem_HG tab_X0 tab_X0 chk_00
  have t11 : Tab (X1.mul X1) (gd l11) 73 := tab_mul one_mem_HG tab_X1 tab_X1 chk_11
  have t23 : Tab (X2.mul X3) (gd l23) 73 := tab_mul one_mem_HG tab_X2 tab_X3 chk_23
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_HG]
  change Q1 quadForm n = Q1 ⇑(0 : ModularForm HG 4) n
  have hn' : n < 73 := by omega
  rw [Q1_zero one_mem_HG quadForm, quadForm, Q1_sub one_mem_HG, Q1_add one_mem_HG,
    Q1_smul one_mem_HG, t23 n hn', t00 n hn', t11 n hn']
  have hz := congrArg toC (chk_quad n hn')
  simpa only [map_sub, map_add, toC_wmul, map_zero] using hz

def X000 : ModularForm HG 6 := (X0.mul X0).mul X0
def X011 : ModularForm HG 6 := X0.mul (X1.mul X1)
def X222 : ModularForm HG 6 := (X2.mul X2).mul X2
def X333 : ModularForm HG 6 := (X3.mul X3).mul X3

/-- `x₀³ − 9x₀x₁² + (1+3ω)x₂³ − (2+3ω)x₃³`. -/
def cubicForm : ModularForm HG 6 :=
  X000 + toC (-9, 0) • X011 + toC (1, 3) • X222 + toC (-2, -3) • X333

theorem cubicForm_eq_zero : cubicForm = 0 := by
  have t000 : Tab X000 (gd l000) 73 :=
    tab_mul one_mem_HG (tab_mul one_mem_HG tab_X0 tab_X0 chk_00) tab_X0 chk_000
  have t011 : Tab X011 (gd l011) 73 :=
    tab_mul one_mem_HG tab_X0 (tab_mul one_mem_HG tab_X1 tab_X1 chk_11) chk_011
  have t222 : Tab X222 (gd l222) 73 :=
    tab_mul one_mem_HG (tab_mul one_mem_HG tab_X2 tab_X2 chk_22) tab_X2 chk_222
  have t333 : Tab X333 (gd l333) 73 :=
    tab_mul one_mem_HG (tab_mul one_mem_HG tab_X3 tab_X3 chk_33) tab_X3 chk_333
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_HG]
  change Q1 cubicForm n = Q1 ⇑(0 : ModularForm HG 6) n
  rw [Q1_zero one_mem_HG cubicForm, cubicForm, Q1_add one_mem_HG, Q1_add one_mem_HG,
    Q1_add one_mem_HG, Q1_smul one_mem_HG, Q1_smul one_mem_HG, Q1_smul one_mem_HG,
    t000 n hn, t011 n hn, t222 n hn, t333 n hn]
  have hz := congrArg toC (chk_cubic n hn)
  simpa only [map_add, toC_wmul, map_zero] using hz

/-- **The quadric**, pointwise on `ℍ`: `x₂x₃ = x₀² + 3x₁²`. -/
theorem X_quad (τ : ℍ) : X2 τ * X3 τ = X0 τ ^ 2 + 3 * X1 τ ^ 2 := by
  have h := congrArg (fun F : ModularForm HG 4 ↦ F τ) quadForm_eq_zero
  change X2 τ * X3 τ - (X0 τ * X0 τ + toC (3, 0) * (X1 τ * X1 τ)) = 0 at h
  rw [toC_int] at h
  push_cast at h
  linear_combination h

/-- **The cubic**, pointwise on `ℍ`: `x₀³ − 9x₀x₁² + (1+3ω)x₂³ − (2+3ω)x₃³ = 0`. -/
theorem X_cubic (τ : ℍ) :
    X0 τ ^ 3 - 9 * X0 τ * X1 τ ^ 2 + toC (1, 3) * X2 τ ^ 3 + toC (-2, -3) * X3 τ ^ 3 = 0 := by
  have h := congrArg (fun F : ModularForm HG 6 ↦ F τ) cubicForm_eq_zero
  change X0 τ * X0 τ * X0 τ + toC (-9, 0) * (X0 τ * (X1 τ * X1 τ)) +
    toC (1, 3) * (X2 τ * X2 τ * X2 τ) + toC (-2, -3) * (X3 τ * X3 τ * X3 τ) = 0 at h
  rw [toC_int] at h
  push_cast at h
  linear_combination h

/-! ### Independence -/

theorem sections_independent : LinearIndependent ℂ X' := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 4) := toC (jx j (secSample k))
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_HG (2 : ℤ)
  have he (j k : Fin 4) : PowerSeries.coeff (secSample k) (L (X' j)) = P j k :=
    tab_X j _ (secSample_lt k)
  have hc (k : Fin 4) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m ↦ PowerSeries.coeff (secSample k) (L m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : Fin 4) : ∑ k, P j k * toC (secInv k i) = if j = i then 3 else 0 := by
    have e := congrArg toC (secCheck j i)
    rw [map_sum] at e
    simp only [toC_wmul] at e
    rw [e]
    split_ifs
    · rw [toC_int]; norm_num
    · exact map_zero _
  have hzero : (∑ k, (∑ j, c j * P j k) * toC (secInv k i)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 9 ↦ (X' (pairs a).1).mul (X' (pairs a).2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 9) := toC (wconv (jx (pairs j).1) (jx (pairs j).2) (prodSample k))
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_HG (4 : ℤ)
  have he (j k : Fin 9) :
      PowerSeries.coeff (prodSample k) (L ((X' (pairs j).1).mul (X' (pairs j).2))) = P j k :=
    tab_mul one_mem_HG (tab_X _) (tab_X _) (fun _ _ ↦ rfl) _ (prodSample_lt k)
  have hc (k : Fin 9) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m ↦ PowerSeries.coeff (prodSample k) (L m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : Fin 9) : ∑ k, P j k * toC (prodInv k i) = if j = i then 9 else 0 := by
    have e := congrArg toC (prodCheck j i)
    rw [map_sum] at e
    simp only [toC_wmul] at e
    rw [e]
    split_ifs
    · rw [toC_int]; norm_num
    · exact map_zero _
  have hzero : (∑ k, (∑ j, c j * P j k) * toC (prodInv k i)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

end

end Paper60.OpusBases.T1R6

#print axioms Paper60.OpusBases.T1R6.X_quad
#print axioms Paper60.OpusBases.T1R6.X_cubic
#print axioms Paper60.OpusBases.T1R6.sections_independent
#print axioms Paper60.OpusBases.T1R6.products_independent
