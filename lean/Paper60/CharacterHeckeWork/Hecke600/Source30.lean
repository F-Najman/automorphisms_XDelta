import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke600: the level-30 newform `f₃₀ ∈ S₂(Γ₀(30))` with `T₇ f₃₀ = -4 f₃₀`

* `EA = η(3τ)η(5τ)η(6τ)η(10τ)` and `EB = η(τ)η(2τ)η(15τ)η(30τ)` are **actual** elements of
  `S₂(Γ₀(30)) = SH (Gamma0 30)`. The character is trivial: the Kronecker scalars are
  `χ₃χ₅χ₆χ₁₀ = (χ₂χ₃χ₅)²` and `χ₁χ₂χ₁₅χ₃₀ = (χ₂χ₃χ₅)²`. The order is positive at every cusp.
* `F30 = EA - EB`. Its `q`-expansion through `q¹¹⁶` is the difference of the kernel jets
  `jetA` (of `q ∏(1-q³ⁿ)(1-q⁵ⁿ)(1-q⁶ⁿ)(1-q¹⁰ⁿ)`) and `jetB` (of `q² ∏(1-qⁿ)(1-q²ⁿ)(1-q¹⁵ⁿ)(1-q³⁰ⁿ)`):
  `F30 = q - q² + q³ + q⁴ - q⁵ - q⁶ - 4q⁷ - …`.
* `T7_F30`: `T₇ F30 = -4 F30` on `S₂(Γ₀(30))`. The proof uses Hecke510's `coeff_hecke` and the
  Sturm bound (`[SL₂(ℤ) : Γ₀(30)] = 72`, bound `12`). The relation is checked on the jets through
  `q⁸⁴` (`hecke7_jet30`, `decide +kernel`).
* `F30_ne_zero`: `a₁(F30) = 1`.

The identification of `F30` with the newform `30a` (PARI) is only a guide and is not used. -/

namespace Paper60.CharacterHeckeWork.Hecke600

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - q³ⁿ)(1 - q⁵ⁿ)(1 - q⁶ⁿ)(1 - q¹⁰ⁿ)` through `q¹¹⁶`. -/
def jetA : Jet := sparseMul 3 (sparseMul 5 (sparseMul 6 (sparseMul 10 (mono 1))))

/-- The jet of `q² ∏ (1 - qⁿ)(1 - q²ⁿ)(1 - q¹⁵ⁿ)(1 - q³⁰ⁿ)` through `q¹¹⁶`. -/
def jetB : Jet := sparseMul 1 (sparseMul 2 (sparseMul 15 (sparseMul 30 (mono 2))))

/-- The `T₇`-relation `b_{7n} + [7 ∣ n]·7·b_{n/7} = -4 bₙ` for `b = a - a'`, through the Sturm
bound `12`. -/
def HeckeListT7 (a a' : List ℤ) : Prop :=
  ∀ n : Fin 13, (a.getD (7 * n) 0 - a'.getD (7 * n) 0) +
      (if 7 ∣ (n : ℕ) then 7 * (a.getD (n / 7) 0 - a'.getD (n / 7) 0) else 0) =
    -4 * (a.getD n 0 - a'.getD n 0)

instance (a a' : List ℤ) : Decidable (HeckeListT7 a a') := by
  unfold HeckeListT7; infer_instance

theorem hecke7_jet30 : HeckeListT7 jetA jetB := by decide +kernel

theorem jet30_one : jetA.getD 1 0 - jetB.getD 1 0 = 1 := by decide +kernel

theorem jet30_seven : jetA.getD 7 0 - jetB.getD 7 0 = -4 := by decide +kernel

/-! ### Divisors of 30 and the exponent vectors -/

theorem divisors30 : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} := by decide

theorem sum_div30 {β : Type*} [AddCommMonoid β] (g : ℕ → β) :
    ∑ δ ∈ (30 : ℕ).divisors, g δ =
      g 1 + (g 2 + (g 3 + (g 5 + (g 6 + (g 10 + (g 15 + g 30)))))) := by
  rw [divisors30]
  simp

theorem prod_div30 {β : Type*} [CommMonoid β] (g : ℕ → β) :
    ∏ δ ∈ (30 : ℕ).divisors, g δ =
      g 1 * (g 2 * (g 3 * (g 5 * (g 6 * (g 10 * (g 15 * g 30)))))) := by
  rw [divisors30]
  simp

/-- `η(3τ)η(5τ)η(6τ)η(10τ)`. -/
def rA (δ : ℕ) : ℤ := if δ = 3 ∨ δ = 5 ∨ δ = 6 ∨ δ = 10 then 1 else 0

/-- `η(τ)η(2τ)η(15τ)η(30τ)`. -/
def rB (δ : ℕ) : ℤ := if δ = 1 ∨ δ = 2 ∨ δ = 15 ∨ δ = 30 then 1 else 0

theorem hkA : ∑ δ ∈ (30 : ℕ).divisors, rA δ = 2 * (2 : ℤ) := by
  rw [sum_div30]; simp [rA]

theorem hkB : ∑ δ ∈ (30 : ℕ).divisors, rB δ = 2 * (2 : ℤ) := by
  rw [sum_div30]; simp [rB]

theorem h24A : (24 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * rA δ := by
  rw [sum_div30]; simp [rA]

theorem h24B : (24 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * rB δ := by
  rw [sum_div30]; simp [rB]

theorem h24'A : (24 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * rA δ := by
  rw [sum_div30]; simp [rA]

theorem h24'B : (24 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * rB δ := by
  rw [sum_div30]; simp [rB]

theorem heA : ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * rA δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_div30]; simp [rA]

theorem heB : ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * rB δ = 24 * ((2 : ℕ) : ℤ) := by
  rw [sum_div30]; simp [rB]

/-! ### Character and cusps -/

theorem coprime_of_mem30 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 30) : IsCoprime (30 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (30 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

theorem kron_sq30 {a d : ℤ} (ha : a ∣ 30) (hd : IsCoprime (30 : ℤ) d) :
    (kroneckerSym a d : ℂ) ^ 2 = 1 :=
  sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left ha))

theorem kron_mul {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (d : ℤ) :
    (kroneckerSym (a * a') d : ℂ) = kroneckerSym a d * kroneckerSym a' d := by
  rw [kroneckerSym_mul_left ha ha', Int.cast_mul]

theorem kron_neg_one_sq (d : ℤ) : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
  rw [zpow_two, ← sq]
  exact sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)

/-- The character of `η(3τ)η(5τ)η(6τ)η(10τ)` is trivial on `Γ₀(30)`. -/
theorem scalar_oneA {d : ℤ} (hd : IsCoprime (30 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (30 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rA δ = 1 := by
  have h2 := kron_sq30 (a := 2) (by norm_num) hd
  have h3 := kron_sq30 (a := 3) (by norm_num) hd
  have h5 := kron_sq30 (a := 5) (by norm_num) hd
  have h6 : (kroneckerSym 6 d : ℂ) = kroneckerSym 2 d * kroneckerSym 3 d := by
    rw [← kron_mul (by norm_num) (by norm_num)]; norm_num
  have h10 : (kroneckerSym 10 d : ℂ) = kroneckerSym 2 d * kroneckerSym 5 d := by
    rw [← kron_mul (by norm_num) (by norm_num)]; norm_num
  rw [kron_neg_one_sq, one_mul, prod_div30]
  simp only [rA]
  norm_num
  rw [h6, h10]
  linear_combination ((kroneckerSym 3 d : ℂ) ^ 2 * (kroneckerSym 5 d : ℂ) ^ 2) * h2 +
    (kroneckerSym 5 d : ℂ) ^ 2 * h3 + h5

/-- The character of `η(τ)η(2τ)η(15τ)η(30τ)` is trivial on `Γ₀(30)`. -/
theorem scalar_oneB {d : ℤ} (hd : IsCoprime (30 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (30 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rB δ = 1 := by
  have h2 := kron_sq30 (a := 2) (by norm_num) hd
  have h3 := kron_sq30 (a := 3) (by norm_num) hd
  have h5 := kron_sq30 (a := 5) (by norm_num) hd
  have h15 : (kroneckerSym 15 d : ℂ) = kroneckerSym 3 d * kroneckerSym 5 d := by
    rw [← kron_mul (by norm_num) (by norm_num)]; norm_num
  have h30 : (kroneckerSym 30 d : ℂ) =
      kroneckerSym 2 d * (kroneckerSym 3 d * kroneckerSym 5 d) := by
    rw [← h15, ← kron_mul (by norm_num) (by norm_num)]; norm_num
  rw [kron_neg_one_sq, one_mul, prod_div30]
  simp only [rB]
  norm_num
  rw [h15, h30]
  linear_combination ((kroneckerSym 3 d : ℂ) ^ 2 * (kroneckerSym 5 d : ℂ) ^ 2) * h2 +
    (kroneckerSym 5 d : ℂ) ^ 2 * h3 + h5

theorem order_posA (c : ℤ) : 0 < etaQuotientOrder 30 rA c := by
  rw [etaQuotientOrder_def, sum_div30]
  simp only [rA]
  norm_num
  have h : 0 < Nat.gcd 3 c.natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h' : (0 : ℚ) < Nat.gcd 3 c.natAbs := by exact_mod_cast h
  positivity

theorem order_posB (c : ℤ) : 0 < etaQuotientOrder 30 rB c := by
  rw [etaQuotientOrder_def, sum_div30]
  simp only [rB]
  norm_num
  positivity

/-! ### The cusp forms -/

/-- **`EA = η(3τ)η(5τ)η(6τ)η(10τ) ∈ S₂(Γ₀(30))`**. -/
noncomputable def EA : SH (Gamma0 30) where
  toFun := fun τ : ℍ ↦ etaQuotient 30 rA τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkA h24A h24'A hγ, scalar_oneA (coprime_of_mem30 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 30 rA
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 30 rA hkA γ).mpr (order_posA _)

/-- **`EB = η(τ)η(2τ)η(15τ)η(30τ) ∈ S₂(Γ₀(30))`**. -/
noncomputable def EB : SH (Gamma0 30) where
  toFun := fun τ : ℍ ↦ etaQuotient 30 rB τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkB h24B h24'B hγ, scalar_oneB (coprime_of_mem30 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 30 rB
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 30 rB hkB γ).mpr (order_posB _)

theorem coe_EA : ⇑EA = fun τ : ℍ ↦ etaQuotient 30 rA τ := rfl
theorem coe_EB : ⇑EB = fun τ : ℍ ↦ etaQuotient 30 rB τ := rfl

/-- The expanded Euler factor `∏ (1 - q^{dn})`. -/
noncomputable def Pd (d : ℕ) (hd : d ≠ 0) : PowerSeries ℤ := expand d hd (pentagonalSeries ℤ)

theorem etaEulerA : Paper60.etaEulerSeries 30 rA 1 =
    X ^ 1 * (Pd 3 (by norm_num) * (Pd 5 (by norm_num) * (Pd 6 (by norm_num) *
      Pd 10 (by norm_num)))) := by
  rw [Paper60.etaEulerSeries, prod_div30]
  simp [Paper60.etaEulerFactor, rA, Pd]

theorem etaEulerB : Paper60.etaEulerSeries 30 rB 2 =
    X ^ 2 * (Pd 1 (by norm_num) * (Pd 2 (by norm_num) * (Pd 15 (by norm_num) *
      Pd 30 (by norm_num)))) := by
  rw [Paper60.etaEulerSeries, prod_div30]
  simp [Paper60.etaEulerFactor, rB, Pd]

theorem represents_jetA : represents jetA (X ^ 1 * (Pd 3 (by norm_num) * (Pd 5 (by norm_num) *
    (Pd 6 (by norm_num) * Pd 10 (by norm_num))))) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 10 (by norm_num)) 6 (by norm_num)) 5 (by norm_num))
    3 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold Pd; ring)

theorem represents_jetB : represents jetB (X ^ 2 * (Pd 1 (by norm_num) * (Pd 2 (by norm_num) *
    (Pd 15 (by norm_num) * Pd 30 (by norm_num))))) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 2) 30 (by norm_num)) 15 (by norm_num)) 2 (by norm_num))
    1 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold Pd; ring)

theorem coeff_EA {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (EA : ℍ → ℂ)).coeff n = (jetA.getD n 0 : ℂ) := by
  rw [coe_EA, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 30 rA 1 heA, coeff_map,
    etaEulerA, ← represents_jetA n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_EB {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (EB : ℍ → ℂ)).coeff n = (jetB.getD n 0 : ℂ) := by
  rw [coe_EB, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 30 rB 2 heB, coeff_map,
    etaEulerB, ← represents_jetB n (by rw [L_eq]; exact hn)]
  simp

/-- **The level-30 form `F30 = η(3τ)η(5τ)η(6τ)η(10τ) - η(τ)η(2τ)η(15τ)η(30τ)`.** -/
noncomputable def F30 : SH (Gamma0 30) := EA - EB

/-- **Coefficients of `F30`** through `q¹¹⁶`. -/
theorem coeff_F30 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (F30 : ℍ → ℂ)).coeff n = ((jetA.getD n 0 - jetB.getD n 0 : ℤ) : ℂ) := by
  rw [← coeffLin_apply, F30, map_sub, coeffLin_apply, coeffLin_apply, coeff_EA hn, coeff_EB hn]
  push_cast
  rfl

theorem coeff_one_F30 : (qExpansion 1 (F30 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_F30 (by norm_num), jet30_one]
  simp

theorem coeff_seven_F30 : (qExpansion 1 (F30 : ℍ → ℂ)).coeff 7 = -4 := by
  rw [coeff_F30 (by norm_num), jet30_seven]
  simp

theorem F30_ne_zero : F30 ≠ 0 := by
  intro h
  have h1 := coeff_one_F30
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G30 : Nat.card (𝒮ℒ ⧸ ((Gamma0 30).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 72 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (30 : ℕ) = 2 * (3 * 5) by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_index 2 (by norm_num), Gamma0_prime_index 3 (by norm_num),
    Gamma0_prime_index 5 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(30))`: coefficients `0, …, 12` determine a form. -/
theorem eq_of_coeff30 (f g : SH (Gamma0 30))
    (h : ∀ n ≤ 12, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G30] at hi
  have hi' : i ≤ 12 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₇ F30 = -4 F30`** on the actual `S₂(Γ₀(30))`. -/
theorem T7_F30 : heckeGamma0 30 7 F30 = (-4 : ℂ) • F30 := by
  apply eq_of_coeff30
  intro n hn
  rw [← coeffLin_apply 30 n ((-4 : ℂ) • F30), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_F30 (n := 7 * n) (by omega),
    coeff_F30 (n := n) (by omega), coeff_F30 (n := n / 7) (by omega)]
  have hk := hecke7_jet30 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h7
  · simp only [h7, ite_true] at hk
    exact_mod_cast hk
  · simp only [h7, ite_false] at hk
    exact_mod_cast hk

/-- Real-eigenvalue form, for `Hecke720.trace_sq_ge_of_eigen` / `Hecke1440.trace_sq_ge_of_two_eigen`. -/
theorem T7_F30_real : heckeGamma0 30 7 F30 = (((-4 : ℝ)) : ℂ) • F30 := by
  rw [T7_F30]; norm_num

/-- Integer-eigenvalue form, for `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`. -/
theorem T7_F30_int : heckeGamma0 30 7 F30 = (((-4 : ℤ)) : ℂ) • F30 := by
  rw [T7_F30]; norm_num

end Paper60.CharacterHeckeWork.Hecke600
