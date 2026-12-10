import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke784: the level-14 source `η(τ)η(2τ)η(7τ)η(14τ) ∈ S₂(Γ₀(14))` with `T₃ = -2`

* `r14`: the exponent vector of `η(τ)η(2τ)η(7τ)η(14τ)` (all `r_δ = 1`, `δ ∣ 14`).
* `E14`: the **actual** element `τ ↦ η(τ)η(2τ)η(7τ)η(14τ)` of `S₂(Γ₀(14)) = SH (Gamma0 14)`:
  trivial character (`etaQuotient_slash_eq_smul`; the scalar is
  `(1/d)(2/d)(7/d)(14/d) = (2/d)²(7/d)² = 1`), holomorphic, positive order at every cusp.
* `coeff_E14`: its `q`-expansion through `q¹¹⁶` is the kernel-computed jet `jet14` of
  `q ∏ (1 - qⁿ)(1 - q²ⁿ)(1 - q⁷ⁿ)(1 - q¹⁴ⁿ)`.
* `T14_E14`: `T₃ E14 = -2 E14` on `S₂(Γ₀(14))`, by Hecke510's `coeff_hecke` and the Sturm bound
  (`[SL₂(ℤ) : Γ₀(14)] = 24`, bound `4`), with the relation checked on `jet14` (`hecke_jet14`).
* `E14_ne_zero`: `a₁(E14) = 1`. -/

namespace Paper60.CharacterHeckeWork.Hecke784

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - qⁿ)(1 - q²ⁿ)(1 - q⁷ⁿ)(1 - q¹⁴ⁿ)` through `q¹¹⁶` (computable). -/
def jet14 : Jet := sparseMul 1 (sparseMul 2 (sparseMul 7 (sparseMul 14 (mono 1))))

/-- The `T₃`-relation `a_{3n} + [3 ∣ n]·3·a_{n/3} = -2 aₙ` through the Sturm bound `4`. -/
def HeckeListT3 (a : List ℤ) : Prop :=
  ∀ n : Fin 5, a.getD (3 * n) 0 + (if 3 ∣ (n : ℕ) then 3 * a.getD (n / 3) 0 else 0) =
    -2 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT3 a) := by unfold HeckeListT3; infer_instance

theorem hecke_jet14 : HeckeListT3 jet14 := by decide +kernel

theorem jet14_one : jet14.getD 1 0 = 1 := by decide +kernel

theorem jet14_three : jet14.getD 3 0 = -2 := by decide +kernel

/-! ### The exponent vector and its sums -/

/-- `η(τ)η(2τ)η(7τ)η(14τ)`: `r_δ = 1` for every `δ ∣ 14`. -/
def r14 (_δ : ℕ) : ℤ := 1

theorem divisors14 : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide

theorem sum_r14 {β : Type*} [AddCommMonoid β] (g : ℕ → ℤ → β) :
    ∑ δ ∈ (14 : ℕ).divisors, g δ (r14 δ) = g 1 1 + (g 2 1 + (g 7 1 + g 14 1)) := by
  rw [divisors14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

theorem prod_r14 {β : Type*} [CommMonoid β] (g : ℕ → ℤ → β) :
    ∏ δ ∈ (14 : ℕ).divisors, g δ (r14 δ) = g 1 1 * (g 2 1 * (g 7 1 * g 14 1)) := by
  rw [divisors14, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

theorem hk14 : ∑ δ ∈ (14 : ℕ).divisors, r14 δ = 2 * (2 : ℤ) :=
  (sum_r14 (fun _ r ↦ r)).trans (by norm_num)

theorem h24_14 : (24 : ℤ) ∣ ∑ δ ∈ (14 : ℕ).divisors, (δ : ℤ) * r14 δ := by
  rw [sum_r14 (fun δ r ↦ (δ : ℤ) * r)]
  norm_num

theorem h24'_14 : (24 : ℤ) ∣ ∑ δ ∈ (14 : ℕ).divisors, ((14 / δ : ℕ) : ℤ) * r14 δ := by
  rw [sum_r14 (fun δ r ↦ ((14 / δ : ℕ) : ℤ) * r)]
  norm_num

theorem he14 : ∑ δ ∈ (14 : ℕ).divisors, (δ : ℤ) * r14 δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_r14 (fun δ r ↦ (δ : ℤ) * r)]
  norm_num

/-! ### Character and cusps -/

theorem coprime_of_mem14 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 14) : IsCoprime (14 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (14 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

/-- The character of `η(τ)η(2τ)η(7τ)η(14τ)` is trivial on `Γ₀(14)`:
`(1/d)(2/d)(7/d)(14/d) = (2/d)²(7/d)² = 1`. -/
theorem scalar_one14 {d : ℤ} (hd : IsCoprime (14 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (14 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ r14 δ = 1 := by
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have h2 : (kroneckerSym 2 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h7 : (kroneckerSym 7 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h14 : kroneckerSym 14 d = kroneckerSym 2 d * kroneckerSym 7 d := by
    rw [show (14 : ℤ) = 2 * 7 by norm_num]
    exact kroneckerSym_mul_left (by norm_num) (by norm_num) d
  rw [hm, one_mul, prod_r14 (fun δ r ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ r)]
  simp only [zpow_one, Nat.cast_one, Nat.cast_ofNat, kroneckerSym_one_left, Int.cast_one,
    one_mul, h14, Int.cast_mul]
  linear_combination ((kroneckerSym 7 d : ℂ) ^ 2) * h2 + h7

/-- `η(τ)η(2τ)η(7τ)η(14τ)` has positive order at every cusp (the `δ = 1` term is `1/24`). -/
theorem order_pos14 (c : ℤ) : 0 < etaQuotientOrder 14 r14 c := by
  rw [etaQuotientOrder_def,
    sum_r14 (fun δ r ↦ ((Nat.gcd δ c.natAbs : ℚ) ^ 2 * (r : ℚ)) / (24 * (δ : ℚ)))]
  simp only [Nat.gcd_one_left]
  positivity

/-! ### The cusp form -/

/-- **`E14 = η(τ)η(2τ)η(7τ)η(14τ) ∈ S₂(Γ₀(14))`**, the actual element of `SH (Gamma0 14)`. -/
noncomputable def E14 : SH (Gamma0 14) where
  toFun := fun τ : ℍ ↦ etaQuotient 14 r14 τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hk14 h24_14 h24'_14 hγ, scalar_one14 (coprime_of_mem14 hγ),
      one_smul]
  holo' := mdifferentiable_etaQuotient 14 r14
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 14 r14 hk14 γ).mpr (order_pos14 _)

theorem coe_E14 : ⇑E14 = fun τ : ℍ ↦ etaQuotient 14 r14 τ := rfl

/-- The expanded Euler factors `∏ (1 - q^{δn})`, `δ ∣ 14`. -/
noncomputable def P1 : PowerSeries ℤ := expand 1 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P2 : PowerSeries ℤ := expand 2 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P7 : PowerSeries ℤ := expand 7 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P14 : PowerSeries ℤ := expand 14 (by norm_num) (pentagonalSeries ℤ)

theorem etaEuler14 :
    Paper60.etaEulerSeries 14 r14 1 = X ^ 1 * (P1 * (P2 * (P7 * P14))) := by
  rw [Paper60.etaEulerSeries, prod_r14 (fun d r ↦ Paper60.etaEulerFactor d r)]
  simp [Paper60.etaEulerFactor, P1, P2, P7, P14]

theorem represents_jet14 : represents jet14 (X ^ 1 * (P1 * (P2 * (P7 * P14)))) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 14 (by norm_num)) 7 (by norm_num)) 2 (by norm_num))
    1 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold P1 P2 P7 P14; ring)

/-- **Coefficients of `E14`** through `q¹¹⁶`: those of `q ∏ (1 - qⁿ)(1 - q²ⁿ)(1 - q⁷ⁿ)(1 - q¹⁴ⁿ)`. -/
theorem coeff_E14 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (E14 : ℍ → ℂ)).coeff n = (jet14.getD n 0 : ℂ) := by
  rw [coe_E14, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 14 r14 1 he14, coeff_map,
    etaEuler14, ← represents_jet14 n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_E14 : (qExpansion 1 (E14 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_E14 (by norm_num), jet14_one]
  simp

theorem coeff_three_E14 : (qExpansion 1 (E14 : ℍ → ℂ)).coeff 3 = -2 := by
  rw [coeff_E14 (by norm_num), jet14_three]
  simp

theorem E14_ne_zero : E14 ≠ 0 := by
  intro h
  have h1 := coeff_one_E14
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G14 : Nat.card (𝒮ℒ ⧸ ((Gamma0 14).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 24 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (14 : ℕ) = 2 * 7 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_index 2 (by norm_num), Gamma0_prime_index 7 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(14))`: coefficients `0, …, 4` determine a form. -/
theorem eq_of_coeff14 (f g : SH (Gamma0 14))
    (h : ∀ n ≤ 4, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G14] at hi
  have hi' : i ≤ 4 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₃ E14 = -2 E14`** on the actual `S₂(Γ₀(14))`. -/
theorem T14_E14 : heckeGamma0 14 3 E14 = (-2 : ℂ) • E14 := by
  apply eq_of_coeff14
  intro n hn
  rw [← coeffLin_apply 14 n ((-2 : ℂ) • E14), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E14 (n := 3 * n) (by omega),
    coeff_E14 (n := n) (by omega), coeff_E14 (n := n / 3) (by omega)]
  have hk := hecke_jet14 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h3
  · simp only [h3, ite_true] at hk
    exact_mod_cast hk
  · simp only [h3, ite_false] at hk
    exact_mod_cast hk

/-- Integer-eigenvalue form, for `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`. -/
theorem T14_E14_int : heckeGamma0 14 3 E14 = (((-2 : ℤ)) : ℂ) • E14 := by
  rw [T14_E14]; norm_num

/-- Real-eigenvalue form, for `Hecke720.trace_sq_ge_of_eigen`. -/
theorem T14_E14_real : heckeGamma0 14 3 E14 = (((-2 : ℝ)) : ℂ) • E14 := by
  rw [T14_E14]; norm_num

end Paper60.CharacterHeckeWork.Hecke784
