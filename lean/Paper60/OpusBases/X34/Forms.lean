import Paper60.OpusBases.X34.RankData
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(34): the canonical basis from Eichler-order theta series

`S₂(Γ₀(34))` has dimension three. The differences `Dₖ = θₖ₊₁ − θ₀` of the theta series of
`X34.Data` (lattices of an Eichler order of level 2 in the quaternion algebra ramified at 17) are
cusp forms on `Γ₀(34)` (`thetaDiffL`: each lattice is isometric to `θ₀` modulo 34), and the
coordinates `y₀ = f₀ + f₁`, `y₁ = f₀ + f₁ − 2f₂`, `y₂ = f₀ − 3f₁` (`y j` below; `f₀, f₁, f₂` the
echelon basis of `S₂(Γ₀(34))`, Sage's `CuspForms(Gamma0(34), 2).basis()`; `y₀, y₂ = f(τ) ± 2f(2τ)`
for the newform `f` of 17a, and `y₁` the newform of 34a) are the combinations
`YD_j y_j = Σₖ YC_jk Dₖ`.

The canonical curve is the plane quartic
`F = −y₀⁴ − 6y₀²y₁² + 8y₁⁴ − 8y₀²y₂² + 6y₁²y₂² + y₂⁴ = 0`
(`y_quartic`; Sturm bound `37` in weight eight, index `54`). The three forms, the six quadratic
monomials and the fourteen quartic monomials other than `y₂⁴` are linearly independent. -/

namespace Paper60.OpusBases.X34

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.SectionSeven.Brandt
open Paper60.IndependentWork.HeckeInclusion (SH)
open Paper60.L21 (Q1)
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 34 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 34 := by
  change gammaDelta 34 ⊤ = Gamma0 34
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem G_eq : G = (Gamma0 34).map (mapGL ℝ) :=
  congrArg (fun K : Subgroup SL(2, ℤ) ↦ K.map (mapGL ℝ)) full_level

/-! ### The forms -/

/-- `Dₖ = θₖ₊₁ − θ₀` on `Γ₀(34)`. -/
def D0 : Fin 3 → SH (Gamma0 34) :=
  ![thetaDiffL th1 th0 iso1, thetaDiffL th2 th0 iso2, thetaDiffL th3 th0 iso3]

/-- `Dₖ = θₖ₊₁ − θ₀` on `G`. -/
def D (k : Fin 3) : CuspForm G 2 := CuspForm.mcast rfl (D0 k) G_eq

/-- The coordinates `y_j = YD_j⁻¹ Σₖ YC_jk Dₖ`. -/
def y (j : Fin 3) : CuspForm G 2 := (YD j : ℂ)⁻¹ • ∑ k, (YC j k : ℂ) • D k

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 54 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 34)
  rw [show (34 : ℕ).primeFactors = {2, 17} by decide +kernel] at h
  simp at h
  omega

theorem sturm8 : sturmLength G 8 = 37 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 37, Q1 F n = (a n : ℂ)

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 37, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The coefficients of `Dₖ` are differences of representation counts. -/
theorem tab_D (k : Fin 3) : Tab (CuspForm.toModularFormₗ (D k)) (jd k) := fun n hn ↦
  (coeffLin_apply 34 n (D0 k)).symm.trans <| by
    fin_cases k
    · exact coeffLin_thetaDiffL th1 th0 iso1 (by omega)
    · exact coeffLin_thetaDiffL th2 th0 iso2 (by omega)
    · exact coeffLin_thetaDiffL th3 th0 iso3 (by omega)

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 3) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 3) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 3) :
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

/-! ### The quartic -/

/-- The quadratic monomial `pairs a` as a weight-four form. -/
def PM (a : Fin 6) : ModularForm G 4 := (Y' (pairs a).1).mul (Y' (pairs a).2)

/-- The quartic monomial with index `m` as a weight-eight form. -/
def QM (m : Fin 15) : ModularForm G 8 := (PM (quads m).1).mul (PM (quads m).2)

theorem tab_PM (a : Fin 6) : Tab (PM a) (jp a) :=
  ((tab_y _).mul (tab_y _)).congr fun n ↦ pair_check a n

theorem tab_QM (m : Fin 15) : Tab (QM m) (jm m) :=
  ((tab_PM _).mul (tab_PM _)).congr fun n ↦ quart_check m n

theorem QM_apply (m : Fin 15) (τ : ℍ) :
    QM m τ = y (pairs (quads m).1).1 τ * y (pairs (quads m).1).2 τ *
      (y (pairs (quads m).2).1 τ * y (pairs (quads m).2).2 τ) := rfl

def quarticForm : ModularForm G 8 :=
  (8 : ℂ) • QM 10 + (6 : ℂ) • QM 12 + QM 14 - QM 0 - (6 : ℂ) • QM 3 - (8 : ℂ) • QM 5

theorem quarticForm_eq_zero : quarticForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm8] at hn
  rw [width_one]
  change cf 8 n quarticForm = cf 8 n 0
  have h (m : Fin 15) : cf 8 n (QM m) = (jm m n : ℂ) := tab_QM m n hn
  simp only [quarticForm, map_add, map_sub, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quartic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quartic**, pointwise on `ℍ`. -/
theorem y_quartic (τ : ℍ) :
    -y 0 τ ^ 4 - 6 * y 0 τ ^ 2 * y 1 τ ^ 2 - 8 * y 0 τ ^ 2 * y 2 τ ^ 2 + 8 * y 1 τ ^ 4 +
      6 * y 1 τ ^ 2 * y 2 τ ^ 2 + y 2 τ ^ 4 = 0 := by
  have h := congrArg (fun F : ModularForm G 8 ↦ F τ) quarticForm_eq_zero
  simp only [quarticForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v0 : QM 0 τ = y 0 τ * y 0 τ * (y 0 τ * y 0 τ) := rfl
  have v3 : QM 3 τ = y 0 τ * y 0 τ * (y 1 τ * y 1 τ) := rfl
  have v5 : QM 5 τ = y 0 τ * y 0 τ * (y 2 τ * y 2 τ) := rfl
  have v10 : QM 10 τ = y 1 τ * y 1 τ * (y 1 τ * y 1 τ) := rfl
  have v12 : QM 12 τ = y 1 τ * y 1 τ * (y 2 τ * y 2 τ) := rfl
  have v14 : QM 14 τ = y 2 τ * y 2 τ * (y 2 τ * y 2 τ) := rfl
  rw [v0, v3, v5, v10, v12, v14] at h
  linear_combination h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm G k) (t : ι → ℕ → ℤ) (ht : ∀ i, Tab (m i) (t i))
    (sample : ι → ℕ) (hs : ∀ j, sample j < 37) (inv : ι → ι → ℤ) (D : ℤ) (hD : D ≠ 0)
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
  independent_of_samples Y' jy tab_y secSample secSample_lt secInv 4 (by decide) secCheck

theorem products_independent : LinearIndependent ℂ PM :=
  independent_of_samples PM jp tab_PM prodSample prodSample_lt prodInv 272 (by decide) prodCheck

/-- The fourteen quartic monomials other than `y₂⁴` (index `14`) are linearly independent. -/
theorem quartics_independent : LinearIndependent ℂ (fun a : Fin 14 ↦ QM a.castSucc) :=
  independent_of_samples (fun a : Fin 14 ↦ QM a.castSucc) (fun a ↦ jm a.castSucc)
    (fun a ↦ tab_QM a.castSucc) quartSample quartSample_lt quartInv 73984 (by decide) quartCheck

end

end Paper60.OpusBases.X34

#print axioms Paper60.OpusBases.X34.y0_ne
#print axioms Paper60.OpusBases.X34.y_quartic
#print axioms Paper60.OpusBases.X34.sections_independent
#print axioms Paper60.OpusBases.X34.products_independent
#print axioms Paper60.OpusBases.X34.quartics_independent
