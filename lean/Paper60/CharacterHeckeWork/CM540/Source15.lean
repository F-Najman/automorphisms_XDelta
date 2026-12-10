import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage CM540: the level-15 source `η(τ)η(3τ)η(5τ)η(15τ) ∈ S₂(Γ₀(15))`, `T₁₁ = -4`, `T₁₇ = 2`

Port of `Hecke784.Source14` (same shape, level 15; nothing there is modified).

* `r15`: all `r_δ = 1`, `δ ∣ 15`.
* `E15`: the **actual** element `τ ↦ η(τ)η(3τ)η(5τ)η(15τ)` of `S₂(Γ₀(15)) = SH (Gamma0 15)`:
  trivial character (scalar `(1/d)(3/d)(5/d)(15/d) = (3/d)²(5/d)² = 1`), holomorphic, positive
  order at every cusp.
* `coeff_E15`: `q`-expansion through `q¹¹⁶` is the kernel jet `jet15`.
* Sturm bound on `Γ₀(15)`: index `24`, bound `4`.
* `T11_E15 : T₁₁ E15 = -4 E15`, `T17_E15 : T₁₇ E15 = 2 E15` (relations checked on `jet15` up to
  `q⁴⁴`, `q⁶⁸`; both inside the certified range).

`11` is inert in `ℚ(√-3)`, `ℚ(i)`, `ℚ(√-15)`, `ℚ(√-5)`; `17` is inert in `ℚ(√-3)`. -/

namespace Paper60.CharacterHeckeWork.CM540

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - qⁿ)(1 - q³ⁿ)(1 - q⁵ⁿ)(1 - q¹⁵ⁿ)` through `q¹¹⁶` (computable). -/
def jet15 : Jet := sparseMul 1 (sparseMul 3 (sparseMul 5 (sparseMul 15 (mono 1))))

/-- The `T₁₁`-relation `a_{11n} + [11 ∣ n]·11·a_{n/11} = -4 aₙ` through the Sturm bound `4`. -/
def HeckeListT11 (a : List ℤ) : Prop :=
  ∀ n : Fin 5, a.getD (11 * n) 0 + (if 11 ∣ (n : ℕ) then 11 * a.getD (n / 11) 0 else 0) =
    -4 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT11 a) := by unfold HeckeListT11; infer_instance

/-- The `T₁₇`-relation `a_{17n} + [17 ∣ n]·17·a_{n/17} = 2 aₙ` through the Sturm bound `4`. -/
def HeckeListT17 (a : List ℤ) : Prop :=
  ∀ n : Fin 5, a.getD (17 * n) 0 + (if 17 ∣ (n : ℕ) then 17 * a.getD (n / 17) 0 else 0) =
    2 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT17 a) := by unfold HeckeListT17; infer_instance

theorem hecke11_jet15 : HeckeListT11 jet15 := by decide +kernel

theorem hecke17_jet15 : HeckeListT17 jet15 := by decide +kernel

theorem jet15_one : jet15.getD 1 0 = 1 := by decide +kernel

theorem jet15_eleven : jet15.getD 11 0 = -4 := by decide +kernel

theorem jet15_seventeen : jet15.getD 17 0 = 2 := by decide +kernel

/-! ### The exponent vector and its sums -/

/-- `η(τ)η(3τ)η(5τ)η(15τ)`: `r_δ = 1` for every `δ ∣ 15`. -/
def r15 (_δ : ℕ) : ℤ := 1

theorem divisors15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide

theorem sum_r15 {β : Type*} [AddCommMonoid β] (g : ℕ → ℤ → β) :
    ∑ δ ∈ (15 : ℕ).divisors, g δ (r15 δ) = g 1 1 + (g 3 1 + (g 5 1 + g 15 1)) := by
  rw [divisors15, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

theorem prod_r15 {β : Type*} [CommMonoid β] (g : ℕ → ℤ → β) :
    ∏ δ ∈ (15 : ℕ).divisors, g δ (r15 δ) = g 1 1 * (g 3 1 * (g 5 1 * g 15 1)) := by
  rw [divisors15, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

theorem hk15 : ∑ δ ∈ (15 : ℕ).divisors, r15 δ = 2 * (2 : ℤ) :=
  (sum_r15 (fun _ r ↦ r)).trans (by norm_num)

theorem h24_15 : (24 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, (δ : ℤ) * r15 δ := by
  rw [sum_r15 (fun δ r ↦ (δ : ℤ) * r)]
  norm_num

theorem h24'_15 : (24 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, ((15 / δ : ℕ) : ℤ) * r15 δ := by
  rw [sum_r15 (fun δ r ↦ ((15 / δ : ℕ) : ℤ) * r)]
  norm_num

theorem he15 : ∑ δ ∈ (15 : ℕ).divisors, (δ : ℤ) * r15 δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_r15 (fun δ r ↦ (δ : ℤ) * r)]
  norm_num

/-! ### Character and cusps -/

theorem coprime_of_mem15 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 15) : IsCoprime (15 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (15 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

/-- The character of `η(τ)η(3τ)η(5τ)η(15τ)` is trivial on `Γ₀(15)`:
`(1/d)(3/d)(5/d)(15/d) = (3/d)²(5/d)² = 1`. -/
theorem scalar_one15 {d : ℤ} (hd : IsCoprime (15 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (15 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ r15 δ = 1 := by
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have h3 : (kroneckerSym 3 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h5 : (kroneckerSym 5 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h15 : kroneckerSym 15 d = kroneckerSym 3 d * kroneckerSym 5 d := by
    rw [show (15 : ℤ) = 3 * 5 by norm_num]
    exact kroneckerSym_mul_left (by norm_num) (by norm_num) d
  rw [hm, one_mul, prod_r15 (fun δ r ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ r)]
  simp only [zpow_one, Nat.cast_one, Nat.cast_ofNat, kroneckerSym_one_left, Int.cast_one,
    one_mul, h15, Int.cast_mul]
  linear_combination ((kroneckerSym 5 d : ℂ) ^ 2) * h3 + h5

/-- `η(τ)η(3τ)η(5τ)η(15τ)` has positive order at every cusp (the `δ = 1` term is `1/24`). -/
theorem order_pos15 (c : ℤ) : 0 < etaQuotientOrder 15 r15 c := by
  rw [etaQuotientOrder_def,
    sum_r15 (fun δ r ↦ ((Nat.gcd δ c.natAbs : ℚ) ^ 2 * (r : ℚ)) / (24 * (δ : ℚ)))]
  simp only [Nat.gcd_one_left]
  positivity

/-! ### The cusp form -/

/-- **`E15 = η(τ)η(3τ)η(5τ)η(15τ) ∈ S₂(Γ₀(15))`**, the actual element of `SH (Gamma0 15)`. -/
noncomputable def E15 : SH (Gamma0 15) where
  toFun := fun τ : ℍ ↦ etaQuotient 15 r15 τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hk15 h24_15 h24'_15 hγ, scalar_one15 (coprime_of_mem15 hγ),
      one_smul]
  holo' := mdifferentiable_etaQuotient 15 r15
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 15 r15 hk15 γ).mpr (order_pos15 _)

theorem coe_E15 : ⇑E15 = fun τ : ℍ ↦ etaQuotient 15 r15 τ := rfl

/-- The expanded Euler factors `∏ (1 - q^{δn})`, `δ ∣ 15`. -/
noncomputable def P1 : PowerSeries ℤ := expand 1 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P3 : PowerSeries ℤ := expand 3 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P5 : PowerSeries ℤ := expand 5 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P15 : PowerSeries ℤ := expand 15 (by norm_num) (pentagonalSeries ℤ)

theorem etaEuler15 :
    Paper60.etaEulerSeries 15 r15 1 = X ^ 1 * (P1 * (P3 * (P5 * P15))) := by
  rw [Paper60.etaEulerSeries, prod_r15 (fun d r ↦ Paper60.etaEulerFactor d r)]
  simp [Paper60.etaEulerFactor, P1, P3, P5, P15]

theorem represents_jet15 : represents jet15 (X ^ 1 * (P1 * (P3 * (P5 * P15)))) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 15 (by norm_num)) 5 (by norm_num)) 3 (by norm_num))
    1 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold P1 P3 P5 P15; ring)

/-- **Coefficients of `E15`** through `q¹¹⁶`. -/
theorem coeff_E15 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (E15 : ℍ → ℂ)).coeff n = (jet15.getD n 0 : ℂ) := by
  rw [coe_E15, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 15 r15 1 he15, coeff_map,
    etaEuler15, ← represents_jet15 n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_E15 : (qExpansion 1 (E15 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_E15 (by norm_num), jet15_one]
  simp

theorem coeff_eleven_E15 : (qExpansion 1 (E15 : ℍ → ℂ)).coeff 11 = -4 := by
  rw [coeff_E15 (by norm_num), jet15_eleven]
  simp

theorem coeff_seventeen_E15 : (qExpansion 1 (E15 : ℍ → ℂ)).coeff 17 = 2 := by
  rw [coeff_E15 (by norm_num), jet15_seventeen]
  simp

theorem E15_ne_zero : E15 ≠ 0 := by
  intro h
  have h1 := coeff_one_E15
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relations -/

theorem index_G15 : Nat.card (𝒮ℒ ⧸ ((Gamma0 15).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 24 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (15 : ℕ) = 3 * 5 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_index 3 (by norm_num), Gamma0_prime_index 5 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(15))`: coefficients `0, …, 4` determine a form. -/
theorem eq_of_coeff15 (f g : SH (Gamma0 15))
    (h : ∀ n ≤ 4, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G15] at hi
  have hi' : i ≤ 4 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₁₁ E15 = -4 E15`** on the actual `S₂(Γ₀(15))`. -/
theorem T11_E15 : heckeGamma0 15 11 E15 = (-4 : ℂ) • E15 := by
  apply eq_of_coeff15
  intro n hn
  rw [← coeffLin_apply 15 n ((-4 : ℂ) • E15), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E15 (n := 11 * n) (by omega),
    coeff_E15 (n := n) (by omega), coeff_E15 (n := n / 11) (by omega)]
  have hk := hecke11_jet15 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h11
  · simp only [h11, ite_true] at hk
    exact_mod_cast hk
  · simp only [h11, ite_false] at hk
    exact_mod_cast hk

/-- **`T₁₇ E15 = 2 E15`** on the actual `S₂(Γ₀(15))`. -/
theorem T17_E15 : heckeGamma0 15 17 E15 = (2 : ℂ) • E15 := by
  apply eq_of_coeff15
  intro n hn
  rw [← coeffLin_apply 15 n ((2 : ℂ) • E15), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E15 (n := 17 * n) (by omega),
    coeff_E15 (n := n) (by omega), coeff_E15 (n := n / 17) (by omega)]
  have hk := hecke17_jet15 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h17
  · simp only [h17, ite_true] at hk
    exact_mod_cast hk
  · simp only [h17, ite_false] at hk
    exact_mod_cast hk

end Paper60.CharacterHeckeWork.CM540
