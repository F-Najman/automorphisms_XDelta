import Paper60.OpusBases.X57.RankData
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(57): the canonical basis from Eichler-order theta series

`S₂(Γ₀(57))` has dimension five. The differences `Dₖ = θₖ₊₁ − θ₀` of the theta series of
`X57.Data` (lattices of an Eichler order of level 3 in the quaternion algebra ramified at 19) are
cusp forms on `Γ₀(57)` (`thetaDiffL`: each lattice is isometric to `θ₀` modulo 57), and the
Atkin–Lehner eigenforms `y₀, y₁, y₂` (the newforms 57a, 57b, 57c) and `y₃, y₄ = f(τ) ± 3f(3τ)`
(`f` the newform of 19a) are the combinations `YD_j y_j = Σₖ YC_jk Dₖ` (`y j` below).

They satisfy the three quadrics of `X57.Net` (`y_rel₁`, `y_rel₂`, `y_rel₃`; Sturm length `27` in
weight four, index `80`). The five forms and the twelve quadratic monomials other than `y₀²`,
`y₀y₁`, `y₁²` are linearly independent. -/

namespace Paper60.OpusBases.X57

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.SectionSeven.Brandt
open Paper60.IndependentWork.HeckeInclusion (SH)
open Paper60.L21 (Q1)
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 57 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 57 := by
  change gammaDelta 57 ⊤ = Gamma0 57
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem G_eq : G = (Gamma0 57).map (mapGL ℝ) :=
  congrArg (fun K : Subgroup SL(2, ℤ) ↦ K.map (mapGL ℝ)) full_level

/-! ### The forms -/

/-- `Dₖ = θₖ₊₁ − θ₀` on `Γ₀(57)`. -/
def D0 : Fin 5 → SH (Gamma0 57) :=
  ![thetaDiffL th1 th0 iso1, thetaDiffL th2 th0 iso2, thetaDiffL th3 th0 iso3,
    thetaDiffL th4 th0 iso4, thetaDiffL th5 th0 iso5]

/-- `Dₖ = θₖ₊₁ − θ₀` on `G`. -/
def D (k : Fin 5) : CuspForm G 2 := CuspForm.mcast rfl (D0 k) G_eq

/-- The coordinates `y_j = YD_j⁻¹ Σₖ YC_jk Dₖ`. -/
def y (j : Fin 5) : CuspForm G 2 := (YD j : ℂ)⁻¹ • ∑ k, (YC j k : ℂ) • D k

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 80 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 57)
  rw [show (57 : ℕ).primeFactors = {3, 19} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 27 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 27, Q1 F n = (a n : ℂ)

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 27, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The coefficients of `Dₖ` are differences of representation counts. -/
theorem tab_D (k : Fin 5) : Tab (CuspForm.toModularFormₗ (D k)) (jd k) := fun n hn ↦
  (coeffLin_apply 57 n (D0 k)).symm.trans <| by
    fin_cases k
    · exact coeffLin_thetaDiffL th1 th0 iso1 (by omega)
    · exact coeffLin_thetaDiffL th2 th0 iso2 (by omega)
    · exact coeffLin_thetaDiffL th3 th0 iso3 (by omega)
    · exact coeffLin_thetaDiffL th4 th0 iso4 (by omega)
    · exact coeffLin_thetaDiffL th5 th0 iso5 (by omega)

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 5) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 5) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 5) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (D k))) = (jd k n : ℂ) :=
    tab_D k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  have hY : (YD j : ℂ) ≠ 0 := by fin_cases j <;> norm_num [YD]
  simp only [y, map_smul, map_sum, hc, smul_eq_mul]
  rw [he, ← mul_assoc, inv_mul_cancel₀ hY, one_mul]

/-- `y₀ ≠ 0`: its `q`-coefficient is `1`. -/
theorem y0_ne : y 0 ≠ 0 := by
  intro h
  have e : Q1 (Y' 0) 1 = 1 := by
    rw [tab_y 0 1 (by norm_num), jy0_one]
    norm_num
  change Q1 (y 0) 1 = 1 at e
  rw [h] at e
  have h0 : Q1 ⇑(0 : CuspForm G 2) 1 = 0 := by
    have := (cf_apply 1 (0 : ModularForm G 2)).symm
    rw [map_zero] at this
    exact this
  rw [h0] at e
  norm_num at e

/-! ### The quadrics -/

/-- The quadratic monomial `pairs a` as a weight-four form. -/
def PM (a : Fin 15) : ModularForm G 4 := (Y' (pairs a).1).mul (Y' (pairs a).2)

theorem tab_PM (a : Fin 15) : Tab (PM a) (jp a) :=
  ((tab_y _).mul (tab_y _)).congr fun n ↦ pair_check a n

theorem PM_apply (a : Fin 15) (τ : ℍ) : PM a τ = y (pairs a).1 τ * y (pairs a).2 τ := rfl

/-- A combination of the products whose table vanishes below the Sturm length is zero. -/
theorem comb_eq_zero (c : Fin 15 → ℤ) (hc : ∀ n : Fin 27, ∑ a, c a * jp a n = 0) :
    ∑ a, (c a : ℂ) • PM a = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n (∑ a, (c a : ℂ) • PM a) = cf 4 n 0
  have h (a : Fin 15) : cf 4 n (PM a) = (jp a n : ℂ) := tab_PM a n hn
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (hc ⟨n, hn⟩)
  push_cast at hz
  exact hz

/-- The pointwise form of `comb_eq_zero`. -/
theorem comb_apply (c : Fin 15 → ℤ) (hc : ∀ n : Fin 27, ∑ a, c a * jp a n = 0) (τ : ℍ) :
    ∑ a, (c a : ℂ) * (y (pairs a).1 τ * y (pairs a).2 τ) = 0 := by
  have h := congrArg (fun F : ModularForm G 4 ↦ F τ) (comb_eq_zero c hc)
  simpa [PM_apply] using h

theorem y_rel₁ (τ : ℍ) :
    12 * y 0 τ ^ 2 - 40 * y 1 τ * y 2 τ + 4 * y 2 τ ^ 2 + 17 * y 3 τ ^ 2 + 7 * y 4 τ ^ 2 = 0 := by
  have h := comb_apply ![12, 0, 0, 0, 0, 0, -40, 0, 0, 4, 0, 0, 17, 0, 7]
    (fun n ↦ by simp [Fin.sum_univ_succ]; linear_combination rel1_check n) τ
  simp [Fin.sum_univ_succ, pairs] at h
  linear_combination h

theorem y_rel₂ (τ : ℍ) : y 0 τ * y 1 τ - 4 * y 0 τ * y 2 τ + 3 * y 3 τ * y 4 τ = 0 := by
  have h := comb_apply ![0, 1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]
    (fun n ↦ by simp [Fin.sum_univ_succ]; linear_combination rel2_check n) τ
  simp [Fin.sum_univ_succ, pairs] at h
  linear_combination h

theorem y_rel₃ (τ : ℍ) :
    4 * y 1 τ ^ 2 - 8 * y 1 τ * y 2 τ + 4 * y 2 τ ^ 2 - 3 * y 3 τ ^ 2 + 3 * y 4 τ ^ 2 = 0 := by
  have h := comb_apply ![0, 0, 0, 0, 0, 4, -8, 0, 0, 4, 0, 0, -3, 0, 3]
    (fun n ↦ by simp [Fin.sum_univ_succ]; linear_combination rel3_check n) τ
  simp [Fin.sum_univ_succ, pairs] at h
  linear_combination h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm G k) (t : ι → ℕ → ℤ) (ht : ∀ i, Tab (m i) (t i))
    (sample : ι → ℕ) (hs : ∀ j, sample j < 27) (inv : ι → ι → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hc : ∀ i j, ∑ k, t i (sample k) * inv k j = if i = j then D else 0) :
    LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j l : ι) := (t j (sample l) : ℂ)
  have he (j l : ι) : cf k (sample l) (m j) = P j l := ht j _ (hs l)
  have hc' (l : ι) : ∑ j, c j * P j l = 0 := by
    have e := congrArg (cf k (sample l)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : ι) : ∑ l, P j l * (inv l i : ℂ) = if j = i then (D : ℂ) else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (hc j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_zero] using e
  have hzero : (∑ l, (∑ j, c j * P j l) * (inv l i : ℂ)) = 0 := by simp [hc']
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hD)

theorem sections_independent : LinearIndependent ℂ Y' :=
  independent_of_samples Y' jy tab_y secSample secSample_lt secInv 12 (by decide) secCheck

/-- The twelve products other than `y₀²`, `y₀y₁`, `y₁²` are linearly independent. -/
theorem products_independent : LinearIndependent ℂ (fun a : Fin 12 ↦ PM (sel a)) :=
  independent_of_samples (fun a : Fin 12 ↦ PM (sel a)) (fun a ↦ jp (sel a))
    (fun a ↦ tab_PM (sel a)) prodSample prodSample_lt prodInv 5472 (by decide) prodCheck

end

end Paper60.OpusBases.X57

#print axioms Paper60.OpusBases.X57.y0_ne
#print axioms Paper60.OpusBases.X57.y_rel₁
#print axioms Paper60.OpusBases.X57.y_rel₂
#print axioms Paper60.OpusBases.X57.y_rel₃
#print axioms Paper60.OpusBases.X57.sections_independent
#print axioms Paper60.OpusBases.X57.products_independent
