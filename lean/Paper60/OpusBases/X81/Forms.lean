import Paper60.OpusBases.X81.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(81): four weight-two cusp forms, the canonical cone and the cyclic cubic

The four eta quotients `e₀, …, e₃` of `X81.Data` are weight-two cusp forms on `Γ₀(81)` with
trivial character. In the basis `y₀ = u = e₃`, `y₁ = x₁ = 3e₂`, `y₂ = x₂ = 9e₁`, `y₃ = Y = 3e₀`
of `S₂(Γ₀(81))` the canonical curve is cut out by the rank-three quadric `y₀ y₂ = y₁²` and the
cubic `y₃³ = y₂³ + 9 y₁³ + 27 y₀³`. Both relations hold on `ℍ` by the Sturm bounds 37 and 55
(`y_quad`, `y_cubic`). The coefficient samples of `X81.RankData` show that the four forms and
the nine products in `pairs` are linearly independent. -/

namespace Paper60.OpusBases.X81

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 81 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 81 := by
  change gammaDelta 81 ⊤ = Gamma0 81
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem eta_weight :
    ∀ i : Fin 4, (∑ δ ∈ (81 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 4) :
    (24 : ℤ) ∣ ∑ δ ∈ (81 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 4, (24 : ℤ) ∣ ∑ δ ∈ (81 : ℕ).divisors, ((81 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 4) (d : ℕ), d ∈ (81 : ℕ).divisors → 0 < etaQuotientOrder 81 (etaExponent i) d := by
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

/-- Representatives of `(ℤ/81)ˣ`. -/
def reps : Fin 54 → ℤ :=
  ![1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37,
    38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73,
    74, 76, 77, 79, 80]

private theorem gcd_reps :
    ∀ (j : Fin 54) (δ : ℕ), δ ∈ (81 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 4) (j : Fin 54),
      (∏ δ ∈ (81 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 81)ˣ, ∃ j : Fin 54, ((reps j : ℤ) : ZMod 81) = u := by
  decide +kernel

/-- **The eta quotients have trivial character on `Γ₀(81)`.** -/
theorem char_top (i : Fin 4) :
    (⊤ : Subgroup (ZMod 81)ˣ) ≤ (etaQuotientChar 81 (etaExponent i) 2 (eta_weight i)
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

def cusp (i : Fin 4) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 81 ⊤ (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i) (char_top i)

theorem coe_cusp (i : Fin 4) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 81 (etaExponent i) τ := rfl

theorem cusp_ne_zero (i : Fin 4) (τ : ℍ) : cusp i τ ≠ 0 :=
  etaQuotient_ne_zero 81 (etaExponent i) τ.im_pos

/-- The change of basis to `y₀ = u, y₁ = x₁, y₂ = x₂, y₃ = Y`. -/
def YC : Fin 4 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 3, 0], ![0, 9, 0, 0], ![3, 0, 0, 0]]

/-- The basis `y₀, …, y₃`. -/
def y (j : Fin 4) : CuspForm G 2 := ∑ i, (YC j i : ℂ) • cusp i

theorem y_apply (j : Fin 4) (τ : ℍ) : y j τ = ∑ i, (YC j i : ℂ) * cusp i τ := by
  simp [y]

/-- `y₁ = 3 e₂`, three times the denominator used for the canonical coordinates. -/
theorem y_one (τ : ℍ) : y 1 τ = 3 * cusp 2 τ := by
  simp only [y_apply, YC, Fin.sum_univ_four]
  norm_num

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 108 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 81)
  rw [show (81 : ℕ).primeFactors = {3} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 37 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem sturm6 : sturmLength G 6 = 55 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 55, Q1 F n = (a n : ℂ)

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 55, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

theorem tab_cusp (i : Fin 4) : Tab (cusp i) (etaJet i) := by
  intro n hn
  simp only [Q1, coe_cusp]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 81 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 81 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega)]
  rfl

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : MF := CuspForm.toModularFormₗ (y j)

theorem jy_eq : ∀ (j : Fin 4) (n : Fin 55), ∑ i, YC j i * etaJet i n = jy j n := by
  decide +kernel

theorem tab_y (j : Fin 4) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 4) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (cusp k))) = (etaJet k n : ℂ) :=
    tab_cusp k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (jy_eq j ⟨n, hn⟩)
  push_cast at he
  simp only [y, map_sum, map_smul, hc, smul_eq_mul]
  exact he

/-! ### The quadric and the cubic -/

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

def cube (j : Fin 4) : ModularForm G 6 := ((Y' j).mul (Y' j)).mul (Y' j)

def cubicForm : ModularForm G 6 :=
  cube 3 - cube 2 - (9 : ℂ) • cube 1 - (27 : ℂ) • cube 0

theorem cubicForm_eq_zero : cubicForm = 0 := by
  have c0 : Tab (cube 0) jc0 :=
    ((((tab_y 0).mul (tab_y 0)).congr fun n ↦ (sq_check n).1).mul (tab_y 0)).congr
      fun n ↦ (cube_check n).1
  have c1 : Tab (cube 1) jc1 :=
    ((((tab_y 1).mul (tab_y 1)).congr fun n ↦ (sq_check n).2.1).mul (tab_y 1)).congr
      fun n ↦ (cube_check n).2.1
  have c2 : Tab (cube 2) jc2 :=
    ((((tab_y 2).mul (tab_y 2)).congr fun n ↦ (sq_check n).2.2.1).mul (tab_y 2)).congr
      fun n ↦ (cube_check n).2.2.1
  have c3 : Tab (cube 3) jc3 :=
    ((((tab_y 3).mul (tab_y 3)).congr fun n ↦ (sq_check n).2.2.2.1).mul (tab_y 3)).congr
      fun n ↦ (cube_check n).2.2.2
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_one]
  change Q1 cubicForm n = Q1 ⇑(0 : ModularForm G 6) n
  rw [Q1_zero cubicForm, cubicForm, Q1_sub', Q1_sub', Q1_sub', Q1_smul', Q1_smul',
    c0 n hn, c1 n hn, c2 n hn, c3 n hn]
  have hz := congrArg (Int.cast : ℤ → ℂ) (cubic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The rank-three quadric**, pointwise on `ℍ`: `y₀ y₂ = y₁²`. -/
theorem y_quad (τ : ℍ) : y 0 τ * y 2 τ = y 1 τ ^ 2 := by
  have h := congrArg (fun F : ModularForm G 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_sub, Pi.sub_apply, zero_apply] at h
  have v1 : ((Y' 0).mul (Y' 2)) τ = y 0 τ * y 2 τ := rfl
  have v2 : ((Y' 1).mul (Y' 1)) τ = y 1 τ * y 1 τ := rfl
  rw [v1, v2] at h
  linear_combination h

/-- **The cyclic cubic**, pointwise on `ℍ`: `y₃³ = y₂³ + 9 y₁³ + 27 y₀³`. -/
theorem y_cubic (τ : ℍ) : y 3 τ ^ 3 = y 2 τ ^ 3 + 9 * y 1 τ ^ 3 + 27 * y 0 τ ^ 3 := by
  have h := congrArg (fun F : ModularForm G 6 ↦ F τ) cubicForm_eq_zero
  simp only [cubicForm, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, zero_apply] at h
  have v (j : Fin 4) : cube j τ = y j τ * y j τ * y j τ := rfl
  rw [v 0, v 1, v 2, v 3] at h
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
  have hi (j : Fin 4) : ∑ k, P j k * (secInv k i : ℂ) = if j = i then 9 else 0 := by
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
  have hi (j : Fin 9) : ∑ k, P j k * (prodInv k i : ℂ) = if j = i then 243 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (prodCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (prodInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

end

end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.y_quad
#print axioms Paper60.OpusBases.X81.y_cubic
#print axioms Paper60.OpusBases.X81.products_independent
