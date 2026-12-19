import Paper60.OpusBases.X60.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(60): seven weight-two cusp forms and the ten canonical quadrics

The seven eta quotients `e₀ = η₄η₁₂η₂₀η₆₀`, `e₁ = η₆η₁₀η₁₂η₂₀`, `e₂ = η₆²η₃₀²`, `e₃ = η₃η₄η₅η₆₀`,
`e₄ = η₃η₅η₆η₁₀`, `e₅ = η₂η₆η₁₀η₃₀`, `e₆ = η₁η₃η₅η₁₅` of `X60.Data` are weight-two cusp forms on
`Γ₀(60)` with trivial character. The echelon basis `y₀, …, y₆` of `S₂(Γ₀(60))`
(`y_k = q^(k+1) + O(q⁸)`, Sage's `CuspForms(Gamma0(60), 2).basis()`) is

`y₀ = 2e₀ − e₁ + 2e₂ − 2e₃ + e₄ + e₅`, `y₁ = e₁`, `y₂ = e₂`, `y₃ = e₀`,
`y₄ = e₁ − e₂ + 2e₃ − e₄ + e₆`, `y₅ = −e₀ + e₁ − e₅`, `y₆ = e₀ − e₁ + e₂ − e₃ + e₅`,

so `y₁ − y₃ − y₅ = e₅` (`y_norm`). The ten quadrics `Q₀, …, Q₉` vanish on the `yᵢ` by the
weight-four Sturm bound 49 (index 144; `y_Q0`, …, `y_Q9`). The coefficient samples of
`X60.RankData` show that the seven forms and the eighteen products in `pairs` are linearly
independent. -/

namespace Paper60.OpusBases.X60

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane
open Paper60.L21 (Q1)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 60 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 60 := by
  change gammaDelta 60 ⊤ = Gamma0 60
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem eta_weight :
    ∀ i : Fin 7, (∑ δ ∈ (60 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 7) :
    (24 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, ((60 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 7) (d : ℕ), d ∈ (60 : ℕ).divisors → 0 < etaQuotientOrder 60 (etaExponent i) d := by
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

/-- Representatives of `(ℤ/60)ˣ`. -/
def reps : Fin 16 → ℤ :=
  ![1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59]

private theorem gcd_reps :
    ∀ (j : Fin 16) (δ : ℕ), δ ∈ (60 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 7) (j : Fin 16),
      (∏ δ ∈ (60 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 60)ˣ, ∃ j : Fin 16, ((reps j : ℤ) : ZMod 60) = u := by
  decide +kernel

/-- **The eta quotients have trivial character on `Γ₀(60)`.** -/
theorem char_top (i : Fin 7) :
    (⊤ : Subgroup (ZMod 60)ˣ) ≤ (etaQuotientChar 60 (etaExponent i) 2 (eta_weight i)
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

def cusp (i : Fin 7) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 60 ⊤ (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i) (char_top i)

theorem coe_cusp (i : Fin 7) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 60 (etaExponent i) τ := rfl

theorem cusp_ne_zero (i : Fin 7) (τ : ℍ) : cusp i τ ≠ 0 :=
  etaQuotient_ne_zero 60 (etaExponent i) τ.im_pos

/-- The basis `y₀, …, y₆`, `y_j = Σᵢ YC j i · eᵢ`. -/
def y (j : Fin 7) : CuspForm G 2 := ∑ i, (YC j i : ℂ) • cusp i

theorem y_apply (j : Fin 7) (τ : ℍ) : y j τ = ∑ i, (YC j i : ℂ) * cusp i τ := by
  simp [y]

/-- `y₁ − y₃ − y₅ = e₅ = η(2τ)η(6τ)η(10τ)η(30τ)`, the denominator used for the canonical
coordinates. -/
theorem y_norm (τ : ℍ) : y 1 τ - y 3 τ - y 5 τ = cusp 5 τ := by
  simp only [y_apply, YC, Fin.sum_univ_seven]
  norm_num
  ring

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 144 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 60)
  rw [show (60 : ℕ).primeFactors = {2, 3, 5} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 49 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 49, Q1 F n = (a n : ℂ)

/-- The `n`-th coefficient as a linear functional on `M_k(G)`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm G k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm G k) : cf k n f = Q1 f n := rfl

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

theorem tab_cusp (i : Fin 7) : Tab (cusp i) (etaJet i) := by
  intro n hn
  simp only [Q1, coe_cusp]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 60 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 60 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega)]
  rfl

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 7) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 7) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 7) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (cusp k))) = (etaJet k n : ℂ) :=
    tab_cusp k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  simp only [y, map_sum, map_smul, hc, smul_eq_mul]
  exact he

/-- `y_j = q^(j+1) + O(q⁸)`: the `y_j` are the echelon basis of `S₂(Γ₀(60))` (Sage's
`CuspForms(Gamma0(60), 2).basis()`). -/
theorem y_echelon (j : Fin 7) (n : ℕ) (hn : n < 8) :
    Q1 (y j) n = if n = (j : ℕ) + 1 then 1 else 0 := by
  have h := tab_y j n (by omega)
  have e : jy j n = if n = (j : ℕ) + 1 then 1 else 0 := echelon_check j ⟨n, hn⟩
  change Q1 (Y' j) n = _
  rw [h, e]
  split_ifs <;> simp

theorem tab2 (a b : Fin 7) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  ((tab_y a).mul (tab_y b)).congr fun n ↦ jq_check a b n

/-! ### The ten quadrics -/

/-- A weight-four form whose first 49 coefficients vanish is zero (Sturm bound). -/
theorem eq_zero_of_coeff {F : ModularForm G 4} (h : ∀ n < 49, cf 4 n F = 0) : F = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n F = cf 4 n 0
  rw [h n hn, map_zero]

/-- Evaluation at `τ` as a linear functional on weight-four forms. -/
def ev (τ : ℍ) : ModularForm G 4 →ₗ[ℂ] ℂ :=
  { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }

theorem ev_mul (τ : ℍ) (a b : Fin 7) : ev τ ((Y' a).mul (Y' b)) = y a τ * y b τ := rfl

/-- `Q₀ = −x₁² + x₀x₂ + x₃x₅ − x₂x₆ − x₄x₆ + x₆²`. -/
def quadForm0 : ModularForm G 4 :=
  (Y' 0).mul (Y' 2) - (Y' 1).mul (Y' 1) + (Y' 3).mul (Y' 5) - (Y' 2).mul (Y' 6) -
    (Y' 4).mul (Y' 6) + (Y' 6).mul (Y' 6)

theorem quadForm0_eq_zero : quadForm0 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm0, map_add, map_sub, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check0 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₀`**, pointwise on `ℍ`. -/
theorem y_Q0 (τ : ℍ) :
    -y 1 τ ^ 2 + y 0 τ * y 2 τ + y 3 τ * y 5 τ - y 2 τ * y 6 τ - y 4 τ * y 6 τ + y 6 τ ^ 2 = 0 := by
  have h := congrArg (ev τ) quadForm0_eq_zero
  simp only [quadForm0, map_add, map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₁ = −x₁x₂ + x₀x₃ + x₁x₆ − 2x₃x₆`. -/
def quadForm1 : ModularForm G 4 :=
  (Y' 0).mul (Y' 3) - (Y' 1).mul (Y' 2) + (Y' 1).mul (Y' 6) - (2 : ℂ) • (Y' 3).mul (Y' 6)

theorem quadForm1_eq_zero : quadForm1 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm1, map_add, map_sub, map_smul, smul_eq_mul, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check1 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₁`**, pointwise on `ℍ`. -/
theorem y_Q1 (τ : ℍ) :
    -y 1 τ * y 2 τ + y 0 τ * y 3 τ + y 1 τ * y 6 τ - 2 * y 3 τ * y 6 τ = 0 := by
  have h := congrArg (ev τ) quadForm1_eq_zero
  simp only [quadForm1, map_add, map_sub, map_smul, smul_eq_mul, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₂ = −x₂² + x₀x₄ − x₃x₅ + x₅² + x₂x₆ − x₄x₆ − 2x₆²`. -/
def quadForm2 : ModularForm G 4 :=
  (Y' 0).mul (Y' 4) - (Y' 2).mul (Y' 2) - (Y' 3).mul (Y' 5) + (Y' 5).mul (Y' 5) +
    (Y' 2).mul (Y' 6) - (Y' 4).mul (Y' 6) - (2 : ℂ) • (Y' 6).mul (Y' 6)

theorem quadForm2_eq_zero : quadForm2 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm2, map_add, map_sub, map_smul, smul_eq_mul, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check2 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₂`**, pointwise on `ℍ`. -/
theorem y_Q2 (τ : ℍ) :
    -y 2 τ ^ 2 + y 0 τ * y 4 τ - y 3 τ * y 5 τ + y 5 τ ^ 2 + y 2 τ * y 6 τ - y 4 τ * y 6 τ -
      2 * y 6 τ ^ 2 = 0 := by
  have h := congrArg (ev τ) quadForm2_eq_zero
  simp only [quadForm2, map_add, map_sub, map_smul, smul_eq_mul, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₃ = −x₂x₃ − x₃x₄ + x₀x₅ − 2x₅x₆`. -/
def quadForm3 : ModularForm G 4 :=
  (Y' 0).mul (Y' 5) - (Y' 2).mul (Y' 3) - (Y' 3).mul (Y' 4) - (2 : ℂ) • (Y' 5).mul (Y' 6)

theorem quadForm3_eq_zero : quadForm3 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm3, map_sub, map_smul, smul_eq_mul, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check3 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₃`**, pointwise on `ℍ`. -/
theorem y_Q3 (τ : ℍ) :
    -y 2 τ * y 3 τ - y 3 τ * y 4 τ + y 0 τ * y 5 τ - 2 * y 5 τ * y 6 τ = 0 := by
  have h := congrArg (ev τ) quadForm3_eq_zero
  simp only [quadForm3, map_sub, map_smul, smul_eq_mul, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₄ = −x₃² + x₀x₆ + x₂x₆ − x₄x₆ − x₆²`. -/
def quadForm4 : ModularForm G 4 :=
  (Y' 0).mul (Y' 6) - (Y' 3).mul (Y' 3) + (Y' 2).mul (Y' 6) - (Y' 4).mul (Y' 6) -
    (Y' 6).mul (Y' 6)

theorem quadForm4_eq_zero : quadForm4 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm4, map_add, map_sub, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check4 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₄`**, pointwise on `ℍ`. -/
theorem y_Q4 (τ : ℍ) :
    -y 3 τ ^ 2 + y 0 τ * y 6 τ + y 2 τ * y 6 τ - y 4 τ * y 6 τ - y 6 τ ^ 2 = 0 := by
  have h := congrArg (ev τ) quadForm4_eq_zero
  simp only [quadForm4, map_add, map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₅ = −x₂² + x₁x₃ − x₃x₅ + 2x₂x₆ − x₆²`. -/
def quadForm5 : ModularForm G 4 :=
  (Y' 1).mul (Y' 3) - (Y' 2).mul (Y' 2) - (Y' 3).mul (Y' 5) + (2 : ℂ) • (Y' 2).mul (Y' 6) -
    (Y' 6).mul (Y' 6)

theorem quadForm5_eq_zero : quadForm5 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm5, map_add, map_sub, map_smul, smul_eq_mul, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check5 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₅`**, pointwise on `ℍ`. -/
theorem y_Q5 (τ : ℍ) :
    -y 2 τ ^ 2 + y 1 τ * y 3 τ - y 3 τ * y 5 τ + 2 * y 2 τ * y 6 τ - y 6 τ ^ 2 = 0 := by
  have h := congrArg (ev τ) quadForm5_eq_zero
  simp only [quadForm5, map_add, map_sub, map_smul, smul_eq_mul, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₆ = −x₂x₃ + x₁x₄ − x₃x₄ + x₁x₆`. -/
def quadForm6 : ModularForm G 4 :=
  (Y' 1).mul (Y' 4) - (Y' 2).mul (Y' 3) - (Y' 3).mul (Y' 4) + (Y' 1).mul (Y' 6)

theorem quadForm6_eq_zero : quadForm6 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm6, map_add, map_sub, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check6 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₆`**, pointwise on `ℍ`. -/
theorem y_Q6 (τ : ℍ) :
    -y 2 τ * y 3 τ + y 1 τ * y 4 τ - y 3 τ * y 4 τ + y 1 τ * y 6 τ = 0 := by
  have h := congrArg (ev τ) quadForm6_eq_zero
  simp only [quadForm6, map_add, map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₇ = −x₃² + x₁x₅ − x₃x₅`. -/
def quadForm7 : ModularForm G 4 :=
  (Y' 1).mul (Y' 5) - (Y' 3).mul (Y' 3) - (Y' 3).mul (Y' 5)

theorem quadForm7_eq_zero : quadForm7 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm7, map_sub, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check7 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₇`**, pointwise on `ℍ`. -/
theorem y_Q7 (τ : ℍ) :
    -y 3 τ ^ 2 + y 1 τ * y 5 τ - y 3 τ * y 5 τ = 0 := by
  have h := congrArg (ev τ) quadForm7_eq_zero
  simp only [quadForm7, map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₈ = −x₃² + x₂x₄ − x₃x₅ + x₅² + x₂x₆ − x₄x₆ − x₆²`. -/
def quadForm8 : ModularForm G 4 :=
  (Y' 2).mul (Y' 4) - (Y' 3).mul (Y' 3) - (Y' 3).mul (Y' 5) + (Y' 5).mul (Y' 5) +
    (Y' 2).mul (Y' 6) - (Y' 4).mul (Y' 6) - (Y' 6).mul (Y' 6)

theorem quadForm8_eq_zero : quadForm8 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm8, map_add, map_sub, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check8 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₈`**, pointwise on `ℍ`. -/
theorem y_Q8 (τ : ℍ) :
    -y 3 τ ^ 2 + y 2 τ * y 4 τ - y 3 τ * y 5 τ + y 5 τ ^ 2 + y 2 τ * y 6 τ - y 4 τ * y 6 τ -
      y 6 τ ^ 2 = 0 := by
  have h := congrArg (ev τ) quadForm8_eq_zero
  simp only [quadForm8, map_add, map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₉ = −x₃x₄ + x₂x₅ − x₃x₆ − x₅x₆`. -/
def quadForm9 : ModularForm G 4 :=
  (Y' 2).mul (Y' 5) - (Y' 3).mul (Y' 4) - (Y' 3).mul (Y' 6) - (Y' 5).mul (Y' 6)

theorem quadForm9_eq_zero : quadForm9 = 0 := eq_zero_of_coeff fun n hn ↦ by
  have h (a b : Fin 7) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm9, map_sub, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check9 ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quadric `Q₉`**, pointwise on `ℍ`. -/
theorem y_Q9 (τ : ℍ) :
    -y 3 τ * y 4 τ + y 2 τ * y 5 τ - y 3 τ * y 6 τ - y 5 τ * y 6 τ = 0 := by
  have h := congrArg (ev τ) quadForm9_eq_zero
  simp only [quadForm9, map_sub, ev_mul, map_zero] at h
  linear_combination h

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
  independent_of_samples Y' secSample (fun j t ↦ jy j (secSample t)) secInv one_ne_zero
    (fun j t ↦ tab_y j _ (secSample_lt t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 18 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by norm_num)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by exact_mod_cast prodVal_check j t))
    prodCheck

end

end Paper60.OpusBases.X60

#print axioms Paper60.OpusBases.X60.y_norm
#print axioms Paper60.OpusBases.X60.y_echelon
#print axioms Paper60.OpusBases.X60.y_Q0
#print axioms Paper60.OpusBases.X60.y_Q9
#print axioms Paper60.OpusBases.X60.sections_independent
#print axioms Paper60.OpusBases.X60.products_independent
