import Paper60.OpusBases.T1R7.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import Paper60.OpusFour.Ramified28
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # Table 1, row 7: four weight-two cusp forms on `Γ_Δ(28)`, the canonical cone and cubic

`Δ = ⟨−1, 19⟩ = {±1, ±3, ±9} ⊂ (ℤ/28)ˣ`, of index two; `X_Δ(28)` has genus four
(`OpusFour.Ramified28.genus_H`). The five eta quotients of `T1R7.Data` (exponents at
1, 2, 4, 7, 14, 28)

* `e₀ = η₁⁻³η₂⁹η₄⁻³η₇η₁₄⁻¹η₂₈` and `e₂ = η₁η₂⁻¹η₄η₇⁻³η₁₄⁹η₂₈⁻³`, with character
  `χ₂₈ = (7/·)` on `Γ₀(28)`,
* `e₁ = η₁⁻¹η₂⁴η₄⁻¹η₇⁻¹η₁₄⁴η₂₈⁻¹`, `e₃ = η₁η₂η₇η₁₄`, `e₄ = η₂η₄η₁₄η₂₈`, with trivial character,

are weight-two cusp forms on `Γ_Δ(28)`: all their characters are trivial on `Δ` (`char_Da`).
In the basis `y₀ = Y = e₀`, `y₁ = W = e₁`, `y₂ = X = e₂`, `y₃ = Z = e₃ − 2e₄` of
`S₂(Γ_Δ(28)) = S₂(28) ⊕ S₂(28, χ₂₈)` the canonical curve is cut out by the cone `y₀ y₂ = y₁²`
(`W² = XY`) and the cubic `y₃³ + 5 y₁² y₃ = y₁ (7 y₂² − y₀²)` (`Z³ + 5W²Z = W(7X² − Y²)`). Both
relations hold on `ℍ` by the Sturm bounds 33 and 49 of the index-96 subgroup (`y_quad`,
`y_cubic`). The coefficient samples of `T1R7.RankData` show that the four forms and the nine
products in `pairs` are linearly independent. -/

namespace Paper60.OpusBases.T1R7

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

/-- The subgroup of Table 1, row 7. -/
abbrev Da : Subgroup (ZMod 28)ˣ := (NormalizerLean.Table1.entries 7).subgroup

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 28 Da
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem eta_weight :
    ∀ i : Fin 5, (∑ δ ∈ (28 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 5) :
    (24 : ℤ) ∣ ∑ δ ∈ (28 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 5, (24 : ℤ) ∣ ∑ δ ∈ (28 : ℕ).divisors, ((28 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 5) (d : ℕ), d ∈ (28 : ℕ).divisors → 0 < etaQuotientOrder 28 (etaExponent i) d := by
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

/-- Representatives of `Δ = {1, 3, 9, 19, 25, 27}`. -/
def reps : Fin 6 → ℤ := ![1, 3, 9, 19, 25, 27]

private theorem gcd_reps :
    ∀ (j : Fin 6) (δ : ℕ), δ ∈ (28 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

/-- The Kronecker products `∏ (δ / d)^{r_δ}` at the representatives of `Δ`. -/
private theorem product_all :
    ∀ (i : Fin 5) (j : Fin 6),
      (∏ δ ∈ (28 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_cover :
    ∀ x ∈ OpusFour.Ramified28.S, ∃ j : Fin 6, ((reps j : ℤ) : ZMod 28) = x := by
  decide +kernel

/-- **The characters of the five eta quotients are trivial on `Δ`.** -/
theorem char_Da (i : Fin 5) :
    Da ≤ (etaQuotientChar 28 (etaExponent i) 2 (eta_weight i)
      (eta_first_congruence i) (eta_second_congruence i)).ker := by
  intro u hu
  obtain ⟨j, hj⟩ := reps_cover _ (OpusFour.Ramified28.mem_Da_iff.mp hu)
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    u hj, zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul,
    Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i δ)

/-- The five eta quotients as weight-two cusp forms on `Γ_Δ(28)`. -/
def cusp (i : Fin 5) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 28 Da (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i) (char_Da i)

theorem coe_cusp (i : Fin 5) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 28 (etaExponent i) τ := rfl

theorem cusp_ne_zero (i : Fin 5) (τ : ℍ) : cusp i τ ≠ 0 :=
  etaQuotient_ne_zero 28 (etaExponent i) τ.im_pos

/-- The change of basis to `y₀ = e₀, y₁ = e₁, y₂ = e₂, y₃ = e₃ − 2e₄`. -/
def YC : Fin 4 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, -2]]

/-- The basis `y₀ = Y, y₁ = W, y₂ = X, y₃ = Z`. -/
def y (j : Fin 4) : CuspForm G 2 := ∑ i, (YC j i : ℂ) • cusp i

theorem y_apply (j : Fin 4) (τ : ℍ) : y j τ = ∑ i, (YC j i : ℂ) * cusp i τ := by
  simp [y]

/-- `y₁ = W = e₁ = η(2τ)⁴η(14τ)⁴/(η(τ)η(4τ)η(7τ)η(28τ))`, the denominator used for the canonical
coordinates. -/
theorem y_one (τ : ℍ) : y 1 τ = cusp 1 τ := by
  simp only [y_apply, YC, Fin.sum_univ_five]
  norm_num

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 96 := OpusFour.Ramified28.H_index

theorem sturm4 : sturmLength G 4 = 33 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem sturm6 : sturmLength G 6 = 49 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 49, Q1 F n = (a n : ℂ)

theorem Q1_add' {k : ℤ} (f g : ModularForm G k) (n : ℕ) : Q1 ⇑(f + g) n = Q1 f n + Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_G, map_add]

theorem Q1_sub' {k : ℤ} (f g : ModularForm G k) (n : ℕ) : Q1 ⇑(f - g) n = Q1 f n - Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_G, map_sub]

theorem Q1_smul' {k : ℤ} (a : ℂ) (f : ModularForm G k) (n : ℕ) :
    Q1 ⇑(a • f) n = a * Q1 f n := by
  simp only [Q1]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G, PowerSeries.coeff_smul,
    smul_eq_mul]

theorem Tab.mul {k₁ k₂ : ℤ} {f : ModularForm G k₁} {g : ModularForm G k₂} {a b : ℕ → ℤ}
    (hf : Tab f a) (hg : Tab g b) : Tab (f.mul g) (conv a b) := by
  intro n hn
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G, PowerSeries.coeff_mul, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := hf p.1 (by omega)
  have h2 := hg p.2 (by omega)
  simp only [Q1] at h1 h2
  rw [h1, h2]

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 49, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

theorem tab_cusp (i : Fin 5) : Tab (cusp i) (etaJet i) := by
  intro n hn
  simp only [Q1, coe_cusp]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 28 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 28 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega)]
  rfl

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : MF := CuspForm.toModularFormₗ (y j)

theorem jy_eq : ∀ (j : Fin 4) (n : Fin 49), ∑ i, YC j i * etaJet i n = jy j n := by
  decide +kernel

theorem tab_y (j : Fin 4) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 5) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (cusp k))) = (etaJet k n : ℂ) :=
    tab_cusp k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (jy_eq j ⟨n, hn⟩)
  push_cast at he
  simp only [y, map_sum, map_smul, hc, smul_eq_mul]
  exact he

/-! ### The cone and the cubic -/

def quadForm : ModularForm G 4 := (Y' 0).mul (Y' 2) - (Y' 1).mul (Y' 1)

private theorem Q1_zero {k : ℤ} (f : ModularForm G k) (n : ℕ) : Q1 ⇑(0 : ModularForm G k) n = 0 := by
  have := Q1_smul' (0 : ℂ) f n
  rw [zero_smul, zero_mul] at this
  exact this

theorem quadForm_eq_zero : quadForm = 0 := by
  have t02 : Tab ((Y' 0).mul (Y' 2)) jp02 :=
    ((tab_y 0).mul (tab_y 2)).congr fun n ↦ (sq_check n).2.2.2.2
  have t11 : Tab ((Y' 1).mul (Y' 1)) jq1 :=
    ((tab_y 1).mul (tab_y 1)).congr fun n ↦ (sq_check n).2.1
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change Q1 quadForm n = Q1 ⇑(0 : ModularForm G 4) n
  rw [Q1_zero quadForm, quadForm, Q1_sub', t02 n (by omega), t11 n (by omega)]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check ⟨n, by omega⟩)
  push_cast at hz
  linear_combination hz

/-- `y₃³`. -/
def cube3 : ModularForm G 6 := ((Y' 3).mul (Y' 3)).mul (Y' 3)
/-- `y₁² y₃`. -/
def m13 : ModularForm G 6 := ((Y' 1).mul (Y' 1)).mul (Y' 3)
/-- `y₂² y₁`. -/
def m21 : ModularForm G 6 := ((Y' 2).mul (Y' 2)).mul (Y' 1)
/-- `y₀² y₁`. -/
def m01 : ModularForm G 6 := ((Y' 0).mul (Y' 0)).mul (Y' 1)

def cubicForm : ModularForm G 6 :=
  cube3 + (5 : ℂ) • m13 - (7 : ℂ) • m21 + m01

theorem cubicForm_eq_zero : cubicForm = 0 := by
  have c3 : Tab cube3 jc3 :=
    ((((tab_y 3).mul (tab_y 3)).congr fun n ↦ (sq_check n).2.2.2.1).mul (tab_y 3)).congr
      fun n ↦ (cube_check n).1
  have c13 : Tab m13 jm13 :=
    ((((tab_y 1).mul (tab_y 1)).congr fun n ↦ (sq_check n).2.1).mul (tab_y 3)).congr
      fun n ↦ (cube_check n).2.1
  have c21 : Tab m21 jm21 :=
    ((((tab_y 2).mul (tab_y 2)).congr fun n ↦ (sq_check n).2.2.1).mul (tab_y 1)).congr
      fun n ↦ (cube_check n).2.2.1
  have c01 : Tab m01 jm01 :=
    ((((tab_y 0).mul (tab_y 0)).congr fun n ↦ (sq_check n).1).mul (tab_y 1)).congr
      fun n ↦ (cube_check n).2.2.2
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_one]
  change Q1 cubicForm n = Q1 ⇑(0 : ModularForm G 6) n
  rw [Q1_zero cubicForm, cubicForm, Q1_add', Q1_sub', Q1_add', Q1_smul', Q1_smul',
    c3 n hn, c13 n hn, c21 n hn, c01 n hn]
  have hz := congrArg (Int.cast : ℤ → ℂ) (cubic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The canonical cone**, pointwise on `ℍ`: `y₀ y₂ = y₁²` (`XY = W²`). -/
theorem y_quad (τ : ℍ) : y 0 τ * y 2 τ = y 1 τ ^ 2 := by
  have h := congrArg (fun F : ModularForm G 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_sub, Pi.sub_apply, zero_apply] at h
  have v1 : ((Y' 0).mul (Y' 2)) τ = y 0 τ * y 2 τ := rfl
  have v2 : ((Y' 1).mul (Y' 1)) τ = y 1 τ * y 1 τ := rfl
  rw [v1, v2] at h
  linear_combination h

/-- **The canonical cubic**, pointwise on `ℍ`: `y₃³ + 5 y₁² y₃ − y₁ (7 y₂² − y₀²) = 0`
(`Z³ + 5W²Z = W(7X² − Y²)`). -/
theorem y_cubic (τ : ℍ) :
    y 3 τ ^ 3 + 5 * y 1 τ ^ 2 * y 3 τ - y 1 τ * (7 * y 2 τ ^ 2 - y 0 τ ^ 2) = 0 := by
  have h := congrArg (fun F : ModularForm G 6 ↦ F τ) cubicForm_eq_zero
  simp only [cubicForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v3 : cube3 τ = y 3 τ * y 3 τ * y 3 τ := rfl
  have v13 : m13 τ = y 1 τ * y 1 τ * y 3 τ := rfl
  have v21 : m21 τ = y 2 τ * y 2 τ * y 1 τ := rfl
  have v01 : m01 τ = y 0 τ * y 0 τ * y 1 τ := rfl
  rw [v3, v13, v21, v01] at h
  linear_combination h

/-! ### Independence -/

theorem sections_independent : LinearIndependent ℂ Y' := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 4) := (jy j (secSample k) : ℂ)
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have he (j k : Fin 4) : PowerSeries.coeff (secSample k) (L (Y' j)) = P j k :=
    tab_y j _ (secSample_lt k)
  have hc (k : Fin 4) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m ↦ PowerSeries.coeff (secSample k) (L m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : Fin 4) : ∑ k, P j k * (secInv k i : ℂ) = if j = i then 8 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (secCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (secInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 9 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 9) := (prodJet (pairs j).1 (pairs j).2 (prodSample k) : ℂ)
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (4 : ℤ)
  have he (j k : Fin 9) :
      PowerSeries.coeff (prodSample k) (L ((Y' (pairs j).1).mul (Y' (pairs j).2))) = P j k :=
    ((tab_y _).mul (tab_y _)) _ (prodSample_lt k)
  have hc (k : Fin 9) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m ↦ PowerSeries.coeff (prodSample k) (L m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : Fin 9) : ∑ k, P j k * (prodInv k i : ℂ) = if j = i then 64 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (prodCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (prodInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

end

end Paper60.OpusBases.T1R7

#print axioms Paper60.OpusBases.T1R7.char_Da
#print axioms Paper60.OpusBases.T1R7.y_quad
#print axioms Paper60.OpusBases.T1R7.y_cubic
#print axioms Paper60.OpusBases.T1R7.products_independent
