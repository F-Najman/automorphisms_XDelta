import Paper60.OpusBases.X38.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(38): the echelon basis from two eta quotients and two Hecke translates

Only two weight-two cusp eta quotients exist on `Γ₀(38)`: `EA = η₂³η₁₉³/(η₁η₃₈)` and
`EB = η₁³η₃₈³/(η₂η₁₉)` (`Hecke570.Source38`). In the echelon basis `f₀, …, f₃` of `S₂(Γ₀(38))`
(`f_j = q^(j+1) + O(q⁵)`) they are `EA = f₀ + f₁ − f₂` and `EB = f₃`. The good-prime Hecke
operators preserve the three-dimensional `W₃₈`-eigenspace containing both, so the basis is
completed with `U₂ = heckeGamma0 38 2`, whose Fourier coefficients are `aₙ(U₂ f) = a₂ₙ(f)`
(`coeff_U`, Tau Ceti's recurrence at a prime dividing the level). With
`b = (EA, EB, T₃ EA, U₂ EB)`:

`f₀ = 2EA − EB + T₃EA`, `2f₁ = −EA − EB − T₃EA + U₂EB`, `2f₂ = EA − 3EB + T₃EA + U₂EB`, `f₃ = EB`.

The canonical curve is cut out by
`Q = X₁² − X₀X₂ + X₂² + X₁X₃ + X₂X₃ + X₃²` and
`C = X₁³ − 3X₀X₂² + 3X₁X₂² + 2X₂³ − X₀²X₃ − 2X₀X₂X₃ + 7X₁X₂X₃ + 3X₂²X₃ − X₀X₃² + 4X₁X₃² +
3X₂X₃² + X₃³`
(`y_quad`, `y_cubic`; Sturm bounds 20 and 30, index 60). The four forms, the nine quadratic
monomials in `pairs` and the fifteen cubic monomials in `triples` are linearly independent. -/

namespace Paper60.OpusBases.X38

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21 HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke570 (EA EB rB coeff_EA coeff_EB)
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 38 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 38 := by
  change gammaDelta 38 ⊤ = Gamma0 38
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem H_le : H ≤ Gamma0 38 := Paper60.gammaDelta_le_gamma0 38 ⊤

/-! ### `U_p` at a prime dividing the level -/

/-- **Fourier coefficients of `U_p f`** for `f ∈ S₂(Γ₀(N))` and a prime `p ∣ N`:
`aₘ(U_p f) = a_(pm)(f)`. Here `U_p` is `heckeGamma0 N p`, the same restriction of Tau Ceti's
`T_p` on `S₂(Γ₁(N))` as at good primes; the diamond term vanishes since `p` is not a unit. -/
theorem coeff_U {N p : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) (hpN : ¬ p.Coprime N)
    (f : SH (Gamma0 N)) (m : ℕ) :
    (qExpansion 1 (heckeGamma0 N p f : ℍ → ℂ)).coeff m =
      (qExpansion 1 (f : ℍ → ℂ)).coeff (p * m) := by
  change (qExpansion 1 (resH (Gamma1_le_Gamma0 N) (heckeGamma0 N p f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (resH (Gamma1_le_Gamma0 N) f : ℍ → ℂ)).coeff (p * m)
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH (Gamma1_le_Gamma0 N) f) m
  rw [diamondOpCuspNat_of_not_coprime 2 hpN, LinearMap.zero_apply, FunLike.coe_zero,
    qExpansion_zero, map_zero, mul_zero, ite_self, add_zero] at he
  exact he

/-! ### The base forms and the echelon basis -/

/-- `T₃ EA`. -/
def T3A : SH (Gamma0 38) := heckeGamma0 38 3 EA

/-- `U₂ EB`. -/
def U2B : SH (Gamma0 38) := heckeGamma0 38 2 EB

/-- The base forms `EA, EB, T₃ EA, U₂ EB`. -/
def base : Fin 4 → SH (Gamma0 38) := ![EA, EB, T3A, U2B]

/-- The echelon basis `f_j = YD j⁻¹ Σᵢ YC j i · bᵢ` of `S₂(Γ₀(38))`. -/
def F (j : Fin 4) : SH (Gamma0 38) := (YD j : ℂ)⁻¹ • ∑ i, (YC j i : ℂ) • base i

/-- The basis `y₀, …, y₃` on `Γ_Δ(38) = Γ₀(38)` with `Δ = ⊤`. -/
def y (j : Fin 4) : CuspForm G 2 := pullback H_le (F j)

theorem coe_y (j : Fin 4) : ⇑(y j) = ⇑(F j) := rfl

theorem F_three : F 3 = EB := by
  simp [F, YC, YD, base, Fin.sum_univ_four]

theorem coeff_base (i : Fin 4) {n : ℕ} (hn : n < 31) :
    coeffLin 38 n (base i) = (jb i n : ℂ) := by
  rw [coeffLin_apply]
  fin_cases i
  · exact coeff_EA (by omega)
  · exact coeff_EB (by omega)
  · change (qExpansion 1 (heckeGamma0 38 3 EA : ℍ → ℂ)).coeff n = (jt3 n : ℂ)
    rw [coeff_hecke (by norm_num) (by norm_num), coeff_EA (by omega)]
    have h := congrArg (Int.cast : ℤ → ℂ) (t3_check ⟨n, hn⟩)
    simp only [jA] at h
    rw [← h]
    split_ifs with h3
    · rw [coeff_EA (by omega)]
      push_cast
      simp
    · simp
  · change (qExpansion 1 (heckeGamma0 38 2 EB : ℍ → ℂ)).coeff n = (ju2 n : ℂ)
    rw [coeff_U (by norm_num) (by decide), coeff_EB (by omega)]
    have h := congrArg (Int.cast : ℤ → ℂ) (u2_check ⟨n, hn⟩)
    simp only [jB] at h
    exact h

theorem coeff_F (j : Fin 4) {n : ℕ} (hn : n < 31) : coeffLin 38 n (F j) = (jy j n : ℂ) := by
  have hY : (YD j : ℂ) ≠ 0 := by fin_cases j <;> norm_num [YD]
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  simp only [F, map_smul, map_sum, smul_eq_mul, coeff_base _ hn]
  rw [he, ← mul_assoc, inv_mul_cancel₀ hY, one_mul]

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 60 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 38)
  rw [show (38 : ℕ).primeFactors = {2, 19} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 21 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem sturm6 : sturmLength G 6 = 31 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 31, Q1 F n = (a n : ℂ)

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 31, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 4) : Tab (Y' j) (jy j) := by
  intro n hn
  have h := coeff_F j hn
  rw [coeffLin_apply] at h
  simp only [Q1]
  rw [show ⇑(Y' j) = ⇑(F j) from funext (CuspForm.toModularFormₗ_apply (y j))]
  exact h

/-- `y_j = q^(j+1) + O(q⁵)`: the `y_j` are the echelon basis `f_j` of `S₂(Γ₀(38))` (Sage's
`CuspForms(Gamma0(38), 2).basis()`). -/
theorem y_echelon (j : Fin 4) (n : ℕ) (hn : n < 5) :
    Q1 (y j) n = if n = (j : ℕ) + 1 then 1 else 0 := by
  have h := coeff_F j (n := n) (by omega)
  rw [coeffLin_apply] at h
  have e : jy j n = if n = (j : ℕ) + 1 then 1 else 0 := echelon_check j ⟨n, hn⟩
  simp only [Q1, coe_y]
  rw [h, e]
  split_ifs <;> simp

theorem tab2 (a b : Fin 4) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  ((tab_y a).mul (tab_y b)).congr fun n ↦ jq_check a b n

theorem tab3 (a b c : Fin 4) : Tab (((Y' a).mul (Y' b)).mul (Y' c)) (cubeJet a b c) :=
  (tab2 a b).mul (tab_y c)

/-! ### The quadric and the cubic -/

def quadForm : ModularForm G 4 :=
  (Y' 1).mul (Y' 1) - (Y' 0).mul (Y' 2) + (Y' 2).mul (Y' 2) + (Y' 1).mul (Y' 3) +
    (Y' 2).mul (Y' 3) + (Y' 3).mul (Y' 3)

theorem quadForm_eq_zero : quadForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n quadForm = cf 4 n 0
  have h (a b : Fin 4) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n (by omega)
  simp only [quadForm, map_add, map_sub, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check ⟨n, by omega⟩)
  push_cast at hz
  linear_combination hz

/-- The cubic monomial `y_a y_b y_c` as a weight-six form. -/
abbrev m3 (a b c : Fin 4) : ModularForm G 6 := ((Y' a).mul (Y' b)).mul (Y' c)

def cubicForm : ModularForm G 6 :=
  m3 1 1 1 - (3 : ℂ) • m3 0 2 2 + (3 : ℂ) • m3 1 2 2 + (2 : ℂ) • m3 2 2 2 - m3 0 0 3 -
    (2 : ℂ) • m3 0 2 3 + (7 : ℂ) • m3 1 2 3 + (3 : ℂ) • m3 2 2 3 - m3 0 3 3 +
    (4 : ℂ) • m3 1 3 3 + (3 : ℂ) • m3 2 3 3 + m3 3 3 3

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

/-- **The canonical quadric** `Q = X₁² − X₀X₂ + X₂² + X₁X₃ + X₂X₃ + X₃²`, pointwise on `ℍ`. -/
theorem y_quad (τ : ℍ) :
    y 1 τ ^ 2 - y 0 τ * y 2 τ + y 2 τ ^ 2 + y 1 τ * y 3 τ + y 2 τ * y 3 τ + y 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm G 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
    zero_apply] at h
  have v (a b : Fin 4) : ((Y' a).mul (Y' b)) τ = y a τ * y b τ := rfl
  simp only [v] at h
  linear_combination h

/-- **The canonical cubic** `C = X₁³ − 3X₀X₂² + 3X₁X₂² + 2X₂³ − X₀²X₃ − 2X₀X₂X₃ + 7X₁X₂X₃ +
3X₂²X₃ − X₀X₃² + 4X₁X₃² + 3X₂X₃² + X₃³`, pointwise on `ℍ`. -/
theorem y_cubic (τ : ℍ) :
    y 1 τ ^ 3 - 3 * y 0 τ * y 2 τ ^ 2 + 3 * y 1 τ * y 2 τ ^ 2 + 2 * y 2 τ ^ 3 -
      y 0 τ ^ 2 * y 3 τ - 2 * y 0 τ * y 2 τ * y 3 τ + 7 * y 1 τ * y 2 τ * y 3 τ +
      3 * y 2 τ ^ 2 * y 3 τ - y 0 τ * y 3 τ ^ 2 + 4 * y 1 τ * y 3 τ ^ 2 +
      3 * y 2 τ * y 3 τ ^ 2 + y 3 τ ^ 3 = 0 := by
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
  independent_of_samples Y' secSample (fun j t ↦ jy j (secSample t)) secInv one_ne_zero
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

end Paper60.OpusBases.X38

#print axioms Paper60.OpusBases.X38.y_echelon
#print axioms Paper60.OpusBases.X38.y_quad
#print axioms Paper60.OpusBases.X38.y_cubic
#print axioms Paper60.OpusBases.X38.sections_independent
#print axioms Paper60.OpusBases.X38.products_independent
#print axioms Paper60.OpusBases.X38.cubic_independent
