import Paper60.OpusBases.Rel40Checks
import Paper60.OpusFour.Row15.FormsModular
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The octic relation on X₀(40)

The three plus eta quotients `a, b, c` of Table 1 row 15 have trivial character on all of
`(ℤ/40)ˣ`, so they are weight-two cusp forms on `Γ₀(40) = Γ_⊤(40)` (`cusp`). Put `f = b + c`,
`g = b` and `W = f·Dg − g·Df` with `D = q d/dq = (2πi)⁻¹ d/dτ`. Then `W` is the weight-six form
`f·ϑg − g·ϑf` (Serre derivatives, the `E₂` terms cancel), and
`f²W² = g⁸ + 8g⁶f² − 2g⁴f⁴ + 8g²f⁶ + f⁸` is an identity of weight-sixteen forms on `Γ₀(40)`,
proved by the Sturm bound `16 · 72 / 12 + 1 = 97` (`relForm_eq_zero`, `relation_values`). The
conic `a(b + c) = 2bc + c²` holds in weight four (`conic_values`). -/

namespace Paper60.OpusBases.Level40

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.OpusFour.Row15 Paper60.L21
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators Manifold

noncomputable section

abbrev H40 : Subgroup SL(2, ℤ) := gammaDelta 40 ⊤
abbrev G40 : Subgroup (GL (Fin 2) ℝ) := H40.map (mapGL ℝ)

/-! ### The character is trivial on `(ℤ/40)ˣ` -/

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

/-- Representatives of `(ℤ/40)ˣ`. -/
def reps : Fin 16 → ℤ := ![1, 3, 7, 9, 11, 13, 17, 19, 21, 23, 27, 29, 31, 33, 37, 39]

private theorem gcd_reps :
    ∀ (j : Fin 16) (δ : ℕ), δ ∈ (40 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem plus_product_all :
    ∀ (i : Fin 3) (j : Fin 16),
      (∏ δ ∈ (40 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (plusExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 40)ˣ, ∃ j : Fin 16, ((reps j : ℤ) : ZMod 40) = u := by
  decide +kernel

/-- **The plus eta quotients have trivial character on `Γ₀(40)`.** -/
theorem plus_char_top (i : Fin 3) : (⊤ : Subgroup (ZMod 40)ˣ) ≤ (plusChar i).ker := by
  intro u _
  obtain ⟨j, hj⟩ := reps_surj u
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (plus_weight i) (plus_first_congruence i) (plus_second_congruence i)
    u hj, zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul,
    Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (plus_product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (plusExponent i δ)

/-! ### The forms -/

/-- `a, b, c` as weight-two cusp forms on `Γ₀(40)`. -/
def cusp (i : Fin 3) : CuspForm G40 2 :=
  etaQuotientCuspFormGammaDelta 40 ⊤ (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_top i)

theorem coe_cusp (i : Fin 3) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 40 (plusExponent i) τ :=
  coe_etaQuotientCuspFormGammaDelta _ _ _ _ _ _ _ _ _

theorem cusp_ne_zero (i : Fin 3) (τ : ℍ) : cusp i τ ≠ 0 := by
  rw [coe_cusp]
  exact etaQuotient_ne_zero 40 (plusExponent i) τ.im_pos

/-- The weight-two modular forms `a, b, c`. -/
abbrev E (i : Fin 3) : ModularForm G40 2 := CuspForm.toModularFormₗ (cusp i)

theorem coe_E (i : Fin 3) : ⇑(E i) = ⇑(cusp i) := rfl

def fF : ModularForm G40 2 := E 1 + E 2
def gF : ModularForm G40 2 := E 1

theorem width_one : G40.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G40 : (1 : ℝ) ∈ G40.strictPeriods := by
  have h := G40.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem gamma0_40_index : (Gamma0 40).index = 72 := by
  rw [show (40 : ℕ) = 2 ^ 3 * 5 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_power_index 2 (by decide) 3 (by decide), Gamma0_prime_index 5 (by decide)]
  norm_num

theorem H40_index : H40.index = 72 := by
  rw [show H40 = Gamma0 40 from gammaDelta_top 40, gamma0_40_index]

theorem sturm16 : sturmLength G40 16 = 97 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H40_index]
  decide

theorem sturm4 : sturmLength G40 4 = 25 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H40_index]
  decide

/-! ### Coefficient tables -/

/-- `F` has the integer coefficients `a` below `97` (width one). -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 97, Q1 F n = (a n : ℂ)

theorem tab_E (i : Fin 3) : Tab (E i) (![ja, jb, jc] i) := by
  intro n hn
  have h1 : Q1 (E i) n = (plusJet40 i n : ℂ) := by
    simp only [Q1, coe_E, coe_cusp]
    rw [qExpansion_etaQuotient_eq_etaEulerSeries 40 (plusExponent i) _ (plus_order_infinity i),
      PowerSeries.coeff_map,
      show etaEulerSeries 40 (plusExponent i) (plusOrder i) = plusSeries i from rfl,
      plusJet40_coeff i n (by omega)]
    rfl
  rw [h1]
  have h2 := jets_check ⟨n, hn⟩
  fin_cases i
  · exact congrArg _ h2.1
  · exact congrArg _ h2.2.1
  · exact congrArg _ h2.2.2

theorem Q1_add' {k : ℤ} (f g : ModularForm G40 k) (n : ℕ) : Q1 ⇑(f + g) n = Q1 f n + Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_G40, map_add]

theorem Q1_sub' {k : ℤ} (f g : ModularForm G40 k) (n : ℕ) : Q1 ⇑(f - g) n = Q1 f n - Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_G40, map_sub]

theorem Q1_smul' {k : ℤ} (c : ℂ) (f : ModularForm G40 k) (n : ℕ) :
    Q1 ⇑(c • f) n = c * Q1 f n := by
  simp only [Q1]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G40, PowerSeries.coeff_smul,
    smul_eq_mul]

theorem Tab.mul {k₁ k₂ : ℤ} {f : ModularForm G40 k₁} {g : ModularForm G40 k₂} {a b : ℕ → ℤ}
    (hf : Tab f a) (hg : Tab g b) : Tab (f.mul g) (conv a b) := by
  intro n hn
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G40, PowerSeries.coeff_mul, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := hf p.1 (by omega)
  have h2 := hg p.2 (by omega)
  simp only [Q1] at h1 h2
  rw [h1, h2]

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 97, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

theorem tab_f : Tab fF jf := by
  intro n hn
  rw [fF, Q1_add', tab_E 1 n hn, tab_E 2 n hn, jf]
  push_cast
  rfl

theorem tab_g : Tab gF jb := tab_E 1
theorem tab_a : Tab (E 0) ja := tab_E 0
theorem tab_c : Tab (E 2) jc := tab_E 2

/-! ### The Wronskian -/

theorem G40_le : G40 ≤ 𝒮ℒ := Subgroup.map_le_range _ _

/-- `W = f·ϑg − g·ϑf`, of weight six. -/
def WF : ModularForm G40 6 :=
  fF.mul (Derivative.serreDerivativeMF 2 gF G40_le) -
    gF.mul (Derivative.serreDerivativeMF 2 fF G40_le)

theorem coe_WF : ⇑WF = ⇑fF * Derivative.normalizedDerivOfComplex ⇑gF -
    ⇑gF * Derivative.normalizedDerivOfComplex ⇑fF := by
  funext τ
  change fF τ * Derivative.serreDerivative ((2 : ℤ) : ℂ) gF τ -
    gF τ * Derivative.serreDerivative ((2 : ℤ) : ℂ) fF τ = _
  simp only [Derivative.serreDerivative_apply, Pi.sub_apply, Pi.mul_apply]
  ring

theorem mf_per' {k : ℤ} (f : ModularForm G40 k) : Function.Periodic (⇑f ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_G40

theorem mf_an' {k : ℤ} (f : ModularForm G40 k) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_G40

theorem tab_D {k : ℤ} (f : ModularForm G40 k) {a : ℕ → ℤ} (hf : Tab f a) :
    Tab (Derivative.normalizedDerivOfComplex ⇑f) (fun n ↦ n * a n) := by
  intro n hn
  rw [coeff_D (mf_per' f) (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f), hf n hn]
  push_cast
  ring

theorem tab_W : Tab WF jW := by
  intro n hn
  have hDf := analyticAt_D (mf_per' fF) (ModularFormClass.holo fF)
    (ModularFormClass.bdd_at_infty fF)
  have hDg := analyticAt_D (mf_per' gF) (ModularFormClass.holo gF)
    (ModularFormClass.bdd_at_infty gF)
  have tDf := tab_D fF tab_f
  have tDg := tab_D gF tab_g
  have hconv : ∀ {F G : ℍ → ℂ} {a b : ℕ → ℤ}, Tab F a → Tab G b →
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 F p.1 * Q1 G p.2 = (conv a b n : ℂ) := by
    intro F G a b hF hG
    rw [conv]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hF p.1 (by omega), hG p.2 (by omega)]
  rw [Q1, coe_WF, qExpansion_sub (an_mul (mf_an' fF) hDg) (an_mul (mf_an' gF) hDf),
    qExpansion_mul (mf_an' fF) hDg, qExpansion_mul (mf_an' gF) hDf, map_sub,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [hconv tab_f tDg, hconv tab_g tDf, ← W_check ⟨n, hn⟩]
  push_cast
  rfl

/-! ### The weight-sixteen relation -/

@[simp] theorem mul_apply' {k₁ k₂ : ℤ} (f : ModularForm G40 k₁) (g : ModularForm G40 k₂) (τ : ℍ) :
    (f.mul g) τ = f τ * g τ := rfl

def f2 : ModularForm G40 4 := fF.mul fF
def g2 : ModularForm G40 4 := gF.mul gF
def W2 : ModularForm G40 12 := WF.mul WF
def f4 : ModularForm G40 8 := f2.mul f2
def g4 : ModularForm G40 8 := g2.mul g2
def f6 : ModularForm G40 12 := f4.mul f2
def g6 : ModularForm G40 12 := g4.mul g2

def t0 : ModularForm G40 16 := f2.mul W2
def t1 : ModularForm G40 16 := g4.mul g4
def t2 : ModularForm G40 16 := g6.mul f2
def t3 : ModularForm G40 16 := g4.mul f4
def t4 : ModularForm G40 16 := g2.mul f6
def t5 : ModularForm G40 16 := f4.mul f4

def relForm : ModularForm G40 16 :=
  t0 - (t1 + (8 : ℂ) • t2 - (2 : ℂ) • t3 + (8 : ℂ) • t4 + t5)

attribute [local irreducible] ja jb jc jW jf2 jg2 jW2 jf4 jg4 jf6 jg6 jf conv

theorem relForm_eq_zero : relForm = 0 := by
  have tf2 : Tab f2 jf2 := (tab_f.mul tab_f).congr fun n ↦ (prod_check n).1
  have tg2 : Tab g2 jg2 := (tab_g.mul tab_g).congr fun n ↦ (prod_check n).2.1
  have tW2 : Tab W2 jW2 := (tab_W.mul tab_W).congr fun n ↦ (prod_check n).2.2.1
  have tf4 : Tab f4 jf4 := (tf2.mul tf2).congr fun n ↦ (prod_check n).2.2.2.1
  have tg4 : Tab g4 jg4 := (tg2.mul tg2).congr fun n ↦ (prod_check n).2.2.2.2.1
  have tf6 : Tab f6 jf6 := (tf4.mul tf2).congr fun n ↦ (prod_check n).2.2.2.2.2.1
  have tg6 : Tab g6 jg6 := (tg4.mul tg2).congr fun n ↦ (prod_check n).2.2.2.2.2.2
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm16] at hn
  rw [width_one]
  change Q1 relForm n = Q1 ⇑(0 : ModularForm G40 16) n
  have h0 : Q1 ⇑(0 : ModularForm G40 16) n = 0 := by
    have := Q1_smul' (0 : ℂ) relForm n
    rw [zero_smul, zero_mul] at this
    exact this
  rw [h0]
  have hz := congrArg (Int.cast : ℤ → ℂ) (rel_check ⟨n, hn⟩)
  push_cast at hz
  simp only [relForm, Q1_sub', Q1_add', Q1_smul']
  have e0 : Tab t0 (conv jf2 jW2) := tf2.mul tW2
  have e1 : Tab t1 (conv jg4 jg4) := tg4.mul tg4
  have e2 : Tab t2 (conv jg6 jf2) := tg6.mul tf2
  have e3 : Tab t3 (conv jg4 jf4) := tg4.mul tf4
  have e4 : Tab t4 (conv jg2 jf6) := tg2.mul tf6
  have e5 : Tab t5 (conv jf4 jf4) := tf4.mul tf4
  rw [e0 n hn, e1 n hn, e2 n hn, e3 n hn, e4 n hn, e5 n hn]
  linear_combination hz

/-- **The octic relation, pointwise on `ℍ`.** -/
theorem relation_values (τ : ℍ) :
    fF τ ^ 2 * WF τ ^ 2 = gF τ ^ 8 + 8 * gF τ ^ 6 * fF τ ^ 2 - 2 * gF τ ^ 4 * fF τ ^ 4 +
      8 * gF τ ^ 2 * fF τ ^ 6 + fF τ ^ 8 := by
  have h := congrArg (fun F : ModularForm G40 16 ↦ F τ) relForm_eq_zero
  simp only [relForm, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v0 : t0 τ = (fF τ * fF τ) * (WF τ * WF τ) := rfl
  have v1 : t1 τ = (gF τ * gF τ) * (gF τ * gF τ) * ((gF τ * gF τ) * (gF τ * gF τ)) := rfl
  have v2 : t2 τ = (gF τ * gF τ) * (gF τ * gF τ) * (gF τ * gF τ) * (fF τ * fF τ) := rfl
  have v3 : t3 τ = (gF τ * gF τ) * (gF τ * gF τ) * ((fF τ * fF τ) * (fF τ * fF τ)) := rfl
  have v4 : t4 τ = (gF τ * gF τ) * ((fF τ * fF τ) * (fF τ * fF τ) * (fF τ * fF τ)) := rfl
  have v5 : t5 τ = (fF τ * fF τ) * (fF τ * fF τ) * ((fF τ * fF τ) * (fF τ * fF τ)) := rfl
  rw [v0, v1, v2, v3, v4, v5] at h
  linear_combination h

/-! ### The conic -/

def conicForm : ModularForm G40 4 :=
  (E 0).mul fF - ((2 : ℂ) • (gF.mul (E 2) : ModularForm G40 4) + (E 2).mul (E 2))

theorem conicForm_eq_zero : conicForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change Q1 conicForm n = Q1 ⇑(0 : ModularForm G40 4) n
  have h0 : Q1 ⇑(0 : ModularForm G40 4) n = 0 := by
    have := Q1_smul' (0 : ℂ) conicForm n
    rw [zero_smul, zero_mul] at this
    exact this
  rw [h0]
  have hz := congrArg (Int.cast : ℤ → ℂ) (conic_check ⟨n, hn⟩)
  push_cast at hz
  simp only [conicForm, Q1_sub', Q1_add', Q1_smul']
  rw [(tab_a.mul tab_f) n (by omega), (tab_g.mul tab_c) n (by omega),
    (tab_c.mul tab_c) n (by omega)]
  linear_combination hz

/-- The conic `a(b + c) = 2bc + c²`, pointwise. -/
theorem conic_values (τ : ℍ) :
    E 0 τ * (E 1 τ + E 2 τ) = 2 * E 1 τ * E 2 τ + E 2 τ ^ 2 := by
  have h := congrArg (fun F : ModularForm G40 4 ↦ F τ) conicForm_eq_zero
  simp only [conicForm, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v0 : ((E 0).mul fF) τ = E 0 τ * (E 1 τ + E 2 τ) := rfl
  have v1 : (gF.mul (E 2)) τ = E 1 τ * E 2 τ := rfl
  have v2 : ((E 2).mul (E 2)) τ = E 2 τ * E 2 τ := rfl
  rw [v0, v1, v2] at h
  linear_combination h

end

end Paper60.OpusBases.Level40

#print axioms Paper60.OpusBases.Level40.plus_char_top
#print axioms Paper60.OpusBases.Level40.relForm_eq_zero
#print axioms Paper60.OpusBases.Level40.relation_values
#print axioms Paper60.OpusBases.Level40.conic_values
