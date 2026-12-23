import Paper60.OpusBases.X100.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(100): seven weight-two eta quotients in toric coordinates and the ten quadrics

The seven eta quotients `z₀, …, z₆` of `X100.Data` (`z₀ = η₂η₁₀²η₅₀`, `z₁ = η₄η₁₀²η₅₀²/η₁₀₀`,
`z₂ = η₂²η₁₀²η₂₅/η₁`, `z₃ = η₂³η₁₀²η₂₅η₁₀₀/(η₁η₄η₅₀)`, `z₄ = η₂²η₁₀²η₁₀₀/η₄`,
`z₅ = η₁η₁₀²η₅₀²/η₂₅`, `z₆ = η₁η₄η₁₀²η₅₀³/(η₂η₂₅η₁₀₀)`) are weight-two cusp forms on `Γ₀(100)` with
trivial character. They satisfy the nine binomials `z₁z₄ = z₂z₅ = z₃z₆ = z₀²`, `z₁z₃ = z₀z₂`,
`z₂z₄ = z₀z₃`, `z₃z₅ = z₀z₄`, `z₄z₆ = z₀z₅`, `z₁z₅ = z₀z₆`, `z₂z₆ = z₀z₁` and the quadric `C` of the
curve, by the weight-four Sturm bound 61 (index 180; `y_Q0`, …, `y_Q9`). The coefficient samples of
`X100.RankData` show that the seven forms and the eighteen products in `pairs` are linearly
independent. -/

namespace Paper60.OpusBases.X100

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane
open Paper60.L21 (Q1)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 100 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 100 := by
  change gammaDelta 100 ⊤ = Gamma0 100
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem eta_weight :
    ∀ i : Fin 7, (∑ δ ∈ (100 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 7) :
    (24 : ℤ) ∣ ∑ δ ∈ (100 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (100 : ℕ).divisors, ((100 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 7) (d : ℕ), d ∈ (100 : ℕ).divisors → 0 < etaQuotientOrder 100 (etaExponent i) d := by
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

/-- Representatives of `(ℤ/100)ˣ`. -/
def reps : Fin 40 → ℤ :=
  ![1, 3, 7, 9, 11, 13, 17, 19, 21, 23, 27, 29, 31, 33, 37, 39, 41, 43, 47, 49, 51, 53, 57, 59,
    61, 63, 67, 69, 71, 73, 77, 79, 81, 83, 87, 89, 91, 93, 97, 99]

private theorem gcd_reps :
    ∀ (j : Fin 40) (δ : ℕ), δ ∈ (100 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 7) (j : Fin 40),
      (∏ δ ∈ (100 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 100)ˣ, ∃ j : Fin 40, ((reps j : ℤ) : ZMod 100) = u := by
  decide +kernel

/-- **The eta quotients have trivial character on `Γ₀(100)`.** -/
theorem char_top (i : Fin 7) :
    (⊤ : Subgroup (ZMod 100)ˣ) ≤ (etaQuotientChar 100 (etaExponent i) 2 (eta_weight i)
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

/-- The eta quotient `zᵢ` as a cusp form on `Γ_Δ(100)`, `Δ = ⊤`. -/
def y (i : Fin 7) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 100 ⊤ (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i) (char_top i)

theorem coe_y (i : Fin 7) :
    ⇑(y i) = fun τ : ℍ ↦ etaQuotient 100 (etaExponent i) τ := rfl

theorem y_ne_zero (i : Fin 7) (τ : ℍ) : y i τ ≠ 0 :=
  etaQuotient_ne_zero 100 (etaExponent i) τ.im_pos

theorem y0_ne : y 0 ≠ 0 := fun h ↦ y_ne_zero 0 UpperHalfPlane.I (by rw [h]; rfl)

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 180 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 100)
  rw [show (100 : ℕ).primeFactors = {2, 5} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 61 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 61, Q1 F n = (a n : ℂ)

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 61, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The forms as modular forms. -/
abbrev Y' (j : Fin 7) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (i : Fin 7) : Tab (Y' i) (etaJet i) := by
  intro n hn
  change Q1 (y i) n = _
  simp only [Q1, coe_y]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 100 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 100 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega)]
  rfl

theorem tab2 (a b : Fin 7) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  ((tab_y a).mul (tab_y b)).congr fun n ↦ jq_check a b n

/-! ### The ten quadrics -/

/-- A weight-four form whose first 61 coefficients vanish is zero (Sturm bound). -/
theorem eq_zero_of_coeff {F : ModularForm G 4} (h : ∀ n < 61, cf 4 n F = 0) : F = 0 := by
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

/-- Products `P a b = z_a z_b` as weight-four forms. -/
abbrev P (a b : Fin 7) : ModularForm G 4 := (Y' a).mul (Y' b)

theorem cf_P {n : ℕ} (hn : n < 61) (a b : Fin 7) : cf 4 n (P a b) = (jq a b n : ℂ) :=
  tab2 a b n hn

/-- `Q₀ = z₁z₄ − z₀²`. -/
theorem y_Q0 (τ : ℍ) : y 1 τ * y 4 τ - y 0 τ ^ 2 = 0 := by
  have h0 : P 1 4 - P 0 0 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check0 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₁ = z₂z₅ − z₀²`. -/
theorem y_Q1 (τ : ℍ) : y 2 τ * y 5 τ - y 0 τ ^ 2 = 0 := by
  have h0 : P 2 5 - P 0 0 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check1 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₂ = z₃z₆ − z₀²`. -/
theorem y_Q2 (τ : ℍ) : y 3 τ * y 6 τ - y 0 τ ^ 2 = 0 := by
  have h0 : P 3 6 - P 0 0 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check2 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₃ = z₁z₃ − z₀z₂`. -/
theorem y_Q3 (τ : ℍ) : y 1 τ * y 3 τ - y 0 τ * y 2 τ = 0 := by
  have h0 : P 1 3 - P 0 2 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check3 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₄ = z₂z₄ − z₀z₃`. -/
theorem y_Q4 (τ : ℍ) : y 2 τ * y 4 τ - y 0 τ * y 3 τ = 0 := by
  have h0 : P 2 4 - P 0 3 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check4 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₅ = z₃z₅ − z₀z₄`. -/
theorem y_Q5 (τ : ℍ) : y 3 τ * y 5 τ - y 0 τ * y 4 τ = 0 := by
  have h0 : P 3 5 - P 0 4 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check5 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₆ = z₄z₆ − z₀z₅`. -/
theorem y_Q6 (τ : ℍ) : y 4 τ * y 6 τ - y 0 τ * y 5 τ = 0 := by
  have h0 : P 4 6 - P 0 5 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check6 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₇ = z₁z₅ − z₀z₆`. -/
theorem y_Q7 (τ : ℍ) : y 1 τ * y 5 τ - y 0 τ * y 6 τ = 0 := by
  have h0 : P 1 5 - P 0 6 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check7 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₈ = z₂z₆ − z₀z₁`. -/
theorem y_Q8 (τ : ℍ) : y 2 τ * y 6 τ - y 0 τ * y 1 τ = 0 := by
  have h0 : P 2 6 - P 0 1 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check8 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, ev_mul, map_zero] at h
  linear_combination h

/-- `Q₉ = C = z₁z₂ + 2z₀² − 2z₀z₁ − 2z₀z₂ + 2z₀z₃ − 2z₀z₄ − 2z₀z₅ + 2z₀z₆ − z₂z₃ − z₃z₄ + z₄z₅ −
z₅z₆ − z₁z₆`, the curve on the del Pezzo surface. -/
theorem y_Q9 (τ : ℍ) :
    y 1 τ * y 2 τ + 2 * y 0 τ ^ 2 - 2 * (y 0 τ * y 1 τ) - 2 * (y 0 τ * y 2 τ) +
      2 * (y 0 τ * y 3 τ) - 2 * (y 0 τ * y 4 τ) - 2 * (y 0 τ * y 5 τ) + 2 * (y 0 τ * y 6 τ) -
      y 2 τ * y 3 τ - y 3 τ * y 4 τ + y 4 τ * y 5 τ - y 5 τ * y 6 τ - y 1 τ * y 6 τ = 0 := by
  have h0 : P 1 2 + (2 : ℂ) • P 0 0 - (2 : ℂ) • P 0 1 - (2 : ℂ) • P 0 2 + (2 : ℂ) • P 0 3 -
      (2 : ℂ) • P 0 4 - (2 : ℂ) • P 0 5 + (2 : ℂ) • P 0 6 - P 2 3 - P 3 4 + P 4 5 - P 5 6 -
      P 1 6 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check9 ⟨n, hn⟩)
    push_cast at hz
    simp only [map_sub, map_add, map_smul, smul_eq_mul, cf_P hn]
    linear_combination hz
  have h := congrArg (ev τ) h0
  simp only [map_sub, map_add, map_smul, smul_eq_mul, ev_mul, map_zero] at h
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
  independent_of_samples Y' secSample secVal secInv (by norm_num : (10 : ℤ) ≠ 0)
    (fun j t ↦ (tab_y j _ (secSample_lt t)).trans (by exact_mod_cast secVal_check j t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 18 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by norm_num : (200 : ℤ) ≠ 0)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by exact_mod_cast prodVal_check j t))
    prodCheck

end

end Paper60.OpusBases.X100

#print axioms Paper60.OpusBases.X100.y0_ne
#print axioms Paper60.OpusBases.X100.y_Q0
#print axioms Paper60.OpusBases.X100.y_Q9
#print axioms Paper60.OpusBases.X100.sections_independent
#print axioms Paper60.OpusBases.X100.products_independent
