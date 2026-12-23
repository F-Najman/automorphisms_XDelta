import Paper60.OpusBases.X61.RankData
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(61): the canonical basis from Brandt theta series

`S₂(Γ₀(61))` has dimension four and contains no eta quotients. The differences
`Dₖ = θₖ₊₁ − θ₀` of the Brandt-module theta series of `X61.Data` are cusp forms on `Γ₀(61)`
(`thetaDiff`), and the coordinates `x_j = 2f_j` (`y j` below), `f₀, …, f₃` the echelon basis of
`S₂(Γ₀(61))` (Sage's `CuspForms(Gamma0(61), 2).basis()`, `f_j = q^(j+1) + O(q⁵)`), are the
combinations `YD_j x_j = Σₖ YC_jk Dₖ`.

The canonical curve is cut out by
`Q = X₁² − X₀X₂ + X₁X₂ + 2X₂² − X₀X₃ + X₁X₃ − X₂X₃ + X₃²` and
`C = 2X₁³ + 6X₁²X₂ + 5X₁X₂² + 6X₂³ − 2X₀²X₃ − 2X₀X₁X₃ − 4X₁²X₃ + 2X₁X₂X₃ − 10X₂²X₃ + 4X₀X₃²
− 5X₁X₃² + 6X₂X₃² − 4X₃³` (`y_quad`, `y_cubic`; Sturm bounds 21 and 32, index 62). The four
forms, the nine quadratic monomials in `pairs` and the fifteen cubic monomials in `triples` are
linearly independent. -/

namespace Paper60.OpusBases.X61

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.SectionSeven.Brandt
open Paper60.L21 (Q1)
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 61 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 61 := by
  change gammaDelta 61 ⊤ = Gamma0 61
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem G_eq : G = (Gamma0 61).map (mapGL ℝ) :=
  congrArg (fun K : Subgroup SL(2, ℤ) ↦ K.map (mapGL ℝ)) full_level

/-! ### The forms -/

/-- `Dₖ = θₖ₊₁ − θ₀` on `G`. -/
def D (k : Fin 4) : CuspForm G 2 := CuspForm.mcast rfl (thetaDiff (grams k.succ) th0) G_eq

/-- The coordinates `x_j = 2f_j = YD_j⁻¹ Σₖ YC_jk Dₖ`. -/
def y (j : Fin 4) : CuspForm G 2 := (YD j : ℂ)⁻¹ • ∑ k, (YC j k : ℂ) • D k

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 62 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 61)
  rw [show (61 : ℕ).primeFactors = {61} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 21 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem sturm6 : sturmLength G 6 = 32 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 32, Q1 F n = (a n : ℂ)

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 32, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The coefficients of `Dₖ` are differences of representation counts. -/
theorem tab_D (k : Fin 4) : Tab (CuspForm.toModularFormₗ (D k)) (jd k) := fun n hn ↦
  (coeffLin_apply 61 n (thetaDiff (grams k.succ) th0)).symm.trans
    (coeffLin_thetaDiff (grams k.succ) th0 (by omega))

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 4) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 4) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (D k))) = (jd k n : ℂ) :=
    tab_D k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  have hY : (YD j : ℂ) ≠ 0 := by fin_cases j <;> norm_num [YD]
  simp only [y, map_smul, map_sum, hc, smul_eq_mul]
  rw [he, ← mul_assoc, inv_mul_cancel₀ hY, one_mul]

/-- `x_j = 2q^(j+1) + O(q⁵)`. -/
theorem y_echelon (j : Fin 4) (n : ℕ) (hn : n < 5) :
    Q1 (y j) n = if n = (j : ℕ) + 1 then 2 else 0 := by
  have h := tab_y j n (by omega)
  have e : jy j n = if n = (j : ℕ) + 1 then 2 else 0 := echelon_check j ⟨n, hn⟩
  change Q1 (Y' j) n = _
  rw [h, e]
  split_ifs <;> simp

/-- `x₃ ≠ 0`: its `q⁴`-coefficient is `2`. -/
theorem y3_ne : y 3 ≠ 0 := by
  intro h
  have e := y_echelon 3 4 (by norm_num)
  rw [h] at e
  have h0 : Q1 ⇑(0 : CuspForm G 2) 4 = 0 := by
    have := (cf_apply 4 (0 : ModularForm G 2)).symm
    rw [map_zero] at this
    exact this
  rw [h0] at e
  norm_num at e

theorem tab2 (a b : Fin 4) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  ((tab_y a).mul (tab_y b)).congr fun n ↦ jq_check a b n

theorem tab3 (a b c : Fin 4) : Tab (((Y' a).mul (Y' b)).mul (Y' c)) (cubeJet a b c) :=
  (tab2 a b).mul (tab_y c)

/-! ### The quadric and the cubic -/

def quadForm : ModularForm G 4 :=
  (Y' 1).mul (Y' 1) - (Y' 0).mul (Y' 2) + (Y' 1).mul (Y' 2) + (2 : ℂ) • (Y' 2).mul (Y' 2) -
    (Y' 0).mul (Y' 3) + (Y' 1).mul (Y' 3) - (Y' 2).mul (Y' 3) + (Y' 3).mul (Y' 3)

theorem quadForm_eq_zero : quadForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n quadForm = cf 4 n 0
  have h (a b : Fin 4) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n (by omega)
  simp only [quadForm, map_add, map_sub, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check ⟨n, by omega⟩)
  push_cast at hz
  linear_combination hz

/-- The cubic monomial `x_a x_b x_c` as a weight-six form. -/
abbrev m3 (a b c : Fin 4) : ModularForm G 6 := ((Y' a).mul (Y' b)).mul (Y' c)

def cubicForm : ModularForm G 6 :=
  (2 : ℂ) • m3 1 1 1 + (6 : ℂ) • m3 1 1 2 + (5 : ℂ) • m3 1 2 2 + (6 : ℂ) • m3 2 2 2 -
    (2 : ℂ) • m3 0 0 3 - (2 : ℂ) • m3 0 1 3 - (4 : ℂ) • m3 1 1 3 + (2 : ℂ) • m3 1 2 3 -
    (10 : ℂ) • m3 2 2 3 + (4 : ℂ) • m3 0 3 3 - (5 : ℂ) • m3 1 3 3 + (6 : ℂ) • m3 2 3 3 -
    (4 : ℂ) • m3 3 3 3

theorem cubicForm_eq_zero : cubicForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_one]
  change cf 6 n cubicForm = cf 6 n 0
  have h (a b c : Fin 4) : cf 6 n (m3 a b c) = (cubeJet a b c n : ℂ) := tab3 a b c n hn
  simp only [cubicForm, map_add, map_sub, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (cubic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The canonical quadric**, pointwise on `ℍ`. -/
theorem y_quad (τ : ℍ) :
    y 1 τ ^ 2 - y 0 τ * y 2 τ + y 1 τ * y 2 τ + 2 * y 2 τ ^ 2 - y 0 τ * y 3 τ + y 1 τ * y 3 τ -
      y 2 τ * y 3 τ + y 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm G 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v (a b : Fin 4) : ((Y' a).mul (Y' b)) τ = y a τ * y b τ := rfl
  simp only [v] at h
  linear_combination h

/-- **The canonical cubic**, pointwise on `ℍ`. -/
theorem y_cubic (τ : ℍ) :
    2 * y 1 τ ^ 3 + 6 * y 1 τ ^ 2 * y 2 τ + 5 * y 1 τ * y 2 τ ^ 2 + 6 * y 2 τ ^ 3 -
      2 * y 0 τ ^ 2 * y 3 τ - 2 * y 0 τ * y 1 τ * y 3 τ - 4 * y 1 τ ^ 2 * y 3 τ +
      2 * y 1 τ * y 2 τ * y 3 τ - 10 * y 2 τ ^ 2 * y 3 τ + 4 * y 0 τ * y 3 τ ^ 2 -
      5 * y 1 τ * y 3 τ ^ 2 + 6 * y 2 τ * y 3 τ ^ 2 - 4 * y 3 τ ^ 3 = 0 := by
  have h := congrArg (fun F : ModularForm G 6 ↦ F τ) cubicForm_eq_zero
  simp only [cubicForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v (a b c : Fin 4) : m3 a b c τ = y a τ * y b τ * y c τ := rfl
  simp only [v] at h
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
  independent_of_samples Y' secSample (fun j t ↦ jy j (secSample t)) secInv (by norm_num)
    (fun j t ↦ tab_y j _ (secSample_lt t)) secCheck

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

end Paper60.OpusBases.X61

#print axioms Paper60.OpusBases.X61.y_echelon
#print axioms Paper60.OpusBases.X61.y3_ne
#print axioms Paper60.OpusBases.X61.y_quad
#print axioms Paper60.OpusBases.X61.y_cubic
#print axioms Paper60.OpusBases.X61.sections_independent
#print axioms Paper60.OpusBases.X61.products_independent
#print axioms Paper60.OpusBases.X61.cubic_independent
