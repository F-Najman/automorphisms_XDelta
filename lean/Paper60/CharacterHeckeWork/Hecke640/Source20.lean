import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke640: the level-20 source `η(2τ)²η(10τ)² ∈ S₂(Γ₀(20))` with `T₃ = -2`

* `r20`: the exponent vector of `η(2τ)²η(10τ)²` on the divisors of `20`.
* `E20`: the **actual** element `τ ↦ η(2τ)²η(10τ)²` of `S₂(Γ₀(20)) = SH (Gamma0 20)`:
  trivial character (`etaQuotient_slash_eq_smul`; the scalar is `(2/d)²(10/d)² = 1`), holomorphic,
  and of positive order at every cusp (`order_pos20`).
* `coeff_E20`: its `q`-expansion through `q¹¹⁶` is the kernel-computed jet `jet20` of
  `q ∏ (1 - q²ⁿ)² (1 - q¹⁰ⁿ)²`.
* `T20_E20`: `T₃ E20 = -2 E20` on `S₂(Γ₀(20))`, by Hecke510's `coeff_hecke` and the Sturm bound
  (`[SL₂(ℤ) : Γ₀(20)] = 36`, bound `6`), with the relation checked on `jet20` (`hecke_jet20`).
* `E20_ne_zero`: `a₁(E20) = 1`. -/

namespace Paper60.CharacterHeckeWork.Hecke640

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - q²ⁿ)² (1 - q¹⁰ⁿ)²` through `q¹¹⁶` (computable). -/
def jet20 : Jet := sparseMul 2 (sparseMul 2 (sparseMul 10 (sparseMul 10 (mono 1))))

/-- The `T₃`-relation `a_{3n} + [3 ∣ n]·3·a_{n/3} = -2 aₙ` through the Sturm bound `6`. -/
def HeckeListT3 (a : List ℤ) : Prop :=
  ∀ n : Fin 7, a.getD (3 * n) 0 + (if 3 ∣ (n : ℕ) then 3 * a.getD (n / 3) 0 else 0) =
    -2 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT3 a) := by unfold HeckeListT3; infer_instance

theorem hecke_jet20 : HeckeListT3 jet20 := by decide +kernel

theorem jet20_one : jet20.getD 1 0 = 1 := by decide +kernel

theorem jet20_three : jet20.getD 3 0 = -2 := by decide +kernel

/-! ### The exponent vector and its sums -/

/-- `η(2τ)²η(10τ)²`: `r₂ = r₁₀ = 2`, all other `r_δ = 0`. -/
def r20 (δ : ℕ) : ℤ := if δ = 2 ∨ δ = 10 then 2 else 0

theorem two_mem : 2 ∈ (20 : ℕ).divisors := by decide
theorem ten_mem : 10 ∈ (20 : ℕ).divisors := by decide

theorem sum_r20 {β : Type*} [AddCommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 0) :
    ∑ δ ∈ (20 : ℕ).divisors, g δ (r20 δ) = g 2 2 + g 10 2 := by
  rw [Finset.sum_eq_add_of_mem 2 10 two_mem ten_mem (by norm_num)]
  · rfl
  · intro c _ hc
    simp [r20, hc.1, hc.2, hg]

theorem prod_r20 {β : Type*} [CommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 1) :
    ∏ δ ∈ (20 : ℕ).divisors, g δ (r20 δ) = g 2 2 * g 10 2 := by
  rw [Finset.prod_eq_mul_of_mem 2 10 two_mem ten_mem (by norm_num)]
  · rfl
  · intro c _ hc
    simp [r20, hc.1, hc.2, hg]

theorem hk20 : ∑ δ ∈ (20 : ℕ).divisors, r20 δ = 2 * (2 : ℤ) :=
  (sum_r20 (fun _ r ↦ r) (fun _ ↦ rfl)).trans (by norm_num)

theorem h24_20 : (24 : ℤ) ∣ ∑ δ ∈ (20 : ℕ).divisors, (δ : ℤ) * r20 δ := by
  rw [sum_r20 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem h24'_20 : (24 : ℤ) ∣ ∑ δ ∈ (20 : ℕ).divisors, ((20 / δ : ℕ) : ℤ) * r20 δ := by
  rw [sum_r20 (fun δ r ↦ ((20 / δ : ℕ) : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem he20 : ∑ δ ∈ (20 : ℕ).divisors, (δ : ℤ) * r20 δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_r20 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

/-! ### Character and cusps -/

theorem coprime_of_mem20 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 20) : IsCoprime (20 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (20 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

/-- The character of `η(2τ)²η(10τ)²` is trivial on `Γ₀(20)`. -/
theorem scalar_one20 {d : ℤ} (hd : IsCoprime (20 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (20 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ r20 δ = 1 := by
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have h2 : (kroneckerSym 2 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h10 : (kroneckerSym 10 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  rw [hm, one_mul, prod_r20 (fun δ r ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ r) (fun _ ↦ zpow_zero _)]
  have e2 : ((kroneckerSym ((2 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (2 : ℤ) = (kroneckerSym 2 d : ℂ) ^ 2 := by
    norm_cast
  have e10 : ((kroneckerSym ((10 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (2 : ℤ) =
      (kroneckerSym 10 d : ℂ) ^ 2 := by
    norm_cast
  rw [e2, e10, h2, h10, one_mul]

/-- `η(2τ)²η(10τ)²` has positive order at every cusp. -/
theorem order_pos20 (c : ℤ) : 0 < etaQuotientOrder 20 r20 c := by
  rw [etaQuotientOrder_def,
    sum_r20 (fun δ r ↦ ((Nat.gcd δ c.natAbs : ℚ) ^ 2 * (r : ℚ)) / (24 * (δ : ℚ)))
      (fun _ ↦ by simp)]
  have h : 0 < Nat.gcd 2 c.natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h' : (0 : ℚ) < Nat.gcd 2 c.natAbs := by exact_mod_cast h
  positivity

/-! ### The cusp form -/

/-- **`E20 = η(2τ)²η(10τ)² ∈ S₂(Γ₀(20))`**, the actual element of `SH (Gamma0 20)`. -/
noncomputable def E20 : SH (Gamma0 20) where
  toFun := fun τ : ℍ ↦ etaQuotient 20 r20 τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hk20 h24_20 h24'_20 hγ, scalar_one20 (coprime_of_mem20 hγ),
      one_smul]
  holo' := mdifferentiable_etaQuotient 20 r20
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 20 r20 hk20 γ).mpr (order_pos20 _)

theorem coe_E20 : ⇑E20 = fun τ : ℍ ↦ etaQuotient 20 r20 τ := rfl

/-- The expanded Euler factors `∏ (1 - q²ⁿ)` and `∏ (1 - q¹⁰ⁿ)`. -/
noncomputable def P2 : PowerSeries ℤ := expand 2 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P10 : PowerSeries ℤ := expand 10 (by norm_num) (pentagonalSeries ℤ)

theorem etaEuler20 : Paper60.etaEulerSeries 20 r20 1 = X ^ 1 * (P2 ^ 2 * P10 ^ 2) := by
  rw [Paper60.etaEulerSeries,
    prod_r20 (fun d r ↦ Paper60.etaEulerFactor d r) (fun δ ↦ by simp [Paper60.etaEulerFactor])]
  simp [Paper60.etaEulerFactor, P2, P10]

theorem represents_jet20 : represents jet20 (X ^ 1 * (P2 ^ 2 * P10 ^ 2)) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 10 (by norm_num)) 10 (by norm_num)) 2 (by norm_num))
    2 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold P2 P10; ring)

/-- **Coefficients of `E20`** through `q¹¹⁶`: those of `q ∏ (1 - q²ⁿ)²(1 - q¹⁰ⁿ)²`. -/
theorem coeff_E20 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (E20 : ℍ → ℂ)).coeff n = (jet20.getD n 0 : ℂ) := by
  rw [coe_E20, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 20 r20 1 he20, coeff_map,
    etaEuler20, ← represents_jet20 n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_E20 : (qExpansion 1 (E20 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_E20 (by norm_num), jet20_one]
  simp

theorem coeff_three_E20 : (qExpansion 1 (E20 : ℍ → ℂ)).coeff 3 = -2 := by
  rw [coeff_E20 (by norm_num), jet20_three]
  simp

theorem E20_ne_zero : E20 ≠ 0 := by
  intro h
  have h1 := coeff_one_E20
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G20 : Nat.card (𝒮ℒ ⧸ ((Gamma0 20).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 36 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_power_index 2 (by norm_num) 2 (by norm_num), Gamma0_prime_index 5 (by norm_num)]
  norm_num

/-- Sturm bound on `S₂(Γ₀(20))`: coefficients `0, …, 6` determine a form. -/
theorem eq_of_coeff20 (f g : SH (Gamma0 20))
    (h : ∀ n ≤ 6, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G20] at hi
  have hi' : i ≤ 6 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₃ E20 = -2 E20`** on the actual `S₂(Γ₀(20))`. -/
theorem T20_E20 : heckeGamma0 20 3 E20 = (-2 : ℂ) • E20 := by
  apply eq_of_coeff20
  intro n hn
  rw [← coeffLin_apply 20 n ((-2 : ℂ) • E20), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E20 (n := 3 * n) (by omega),
    coeff_E20 (n := n) (by omega), coeff_E20 (n := n / 3) (by omega)]
  have hk := hecke_jet20 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h3
  · simp only [h3, ite_true] at hk
    exact_mod_cast hk
  · simp only [h3, ite_false] at hk
    exact_mod_cast hk

/-- Integer-eigenvalue form, for `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`. -/
theorem T20_E20_int : heckeGamma0 20 3 E20 = (((-2 : ℤ)) : ℂ) • E20 := by
  rw [T20_E20]; norm_num

end Paper60.CharacterHeckeWork.Hecke640
