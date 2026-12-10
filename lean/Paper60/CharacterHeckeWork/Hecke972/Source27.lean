import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke972: the level-27 source `η(3τ)²η(9τ)² ∈ S₂(Γ₀(27))` with `T₁₃ = 5`

* `r27`: the exponent vector of `η(3τ)²η(9τ)²` on the divisors of `27`.
* `E27`: the **actual** element `τ ↦ η(3τ)²η(9τ)²` of `S₂(Γ₀(27)) = SH (Gamma0 27)`:
  trivial character (`etaQuotient_slash_eq_smul`; the scalar is `(3/d)²(9/d)² = 1`), holomorphic,
  and of positive order at every cusp (`order_pos27`).
* `coeff_E27`: its `q`-expansion through `q¹¹⁶` is the kernel-computed jet `jet27` of
  `q ∏ (1 - q³ⁿ)² (1 - q⁹ⁿ)²`.
* `T27_E27`: `T₁₃ E27 = 5 E27` on `S₂(Γ₀(27))`, by Hecke510's `coeff_hecke` and the Sturm bound
  (`[SL₂(ℤ) : Γ₀(27)] = 36`, bound `6`), with the relation checked on `jet27` (`hecke_jet27`,
  coefficients up to `q⁷⁸`).
* `E27_ne_zero`: `a₁(E27) = 1`.

Template: `Hecke3072/Source32.lean` (level 32, `ℓ = 5`). -/

namespace Paper60.CharacterHeckeWork.Hecke972

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - q³ⁿ)² (1 - q⁹ⁿ)²` through `q¹¹⁶` (computable). -/
def jet27 : Jet := sparseMul 3 (sparseMul 3 (sparseMul 9 (sparseMul 9 (mono 1))))

/-- The `T₁₃`-relation `a_{13n} + [13 ∣ n]·13·a_{n/13} = 5 aₙ` through the Sturm bound `6`. -/
def HeckeListT13 (a : List ℤ) : Prop :=
  ∀ n : Fin 7, a.getD (13 * n) 0 + (if 13 ∣ (n : ℕ) then 13 * a.getD (n / 13) 0 else 0) =
    5 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT13 a) := by unfold HeckeListT13; infer_instance

theorem hecke_jet27 : HeckeListT13 jet27 := by decide +kernel

theorem jet27_one : jet27.getD 1 0 = 1 := by decide +kernel

theorem jet27_thirteen : jet27.getD 13 0 = 5 := by decide +kernel

/-! ### The exponent vector and its sums -/

/-- `η(3τ)²η(9τ)²`: `r₃ = r₉ = 2`, all other `r_δ = 0`. -/
def r27 (δ : ℕ) : ℤ := if δ = 3 ∨ δ = 9 then 2 else 0

theorem three_mem : 3 ∈ (27 : ℕ).divisors := by decide
theorem nine_mem : 9 ∈ (27 : ℕ).divisors := by decide

theorem sum_r27 {β : Type*} [AddCommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 0) :
    ∑ δ ∈ (27 : ℕ).divisors, g δ (r27 δ) = g 3 2 + g 9 2 := by
  rw [Finset.sum_eq_add_of_mem 3 9 three_mem nine_mem (by norm_num)]
  · rfl
  · intro c _ hc
    simp [r27, hc.1, hc.2, hg]

theorem prod_r27 {β : Type*} [CommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 1) :
    ∏ δ ∈ (27 : ℕ).divisors, g δ (r27 δ) = g 3 2 * g 9 2 := by
  rw [Finset.prod_eq_mul_of_mem 3 9 three_mem nine_mem (by norm_num)]
  · rfl
  · intro c _ hc
    simp [r27, hc.1, hc.2, hg]

theorem hk27 : ∑ δ ∈ (27 : ℕ).divisors, r27 δ = 2 * (2 : ℤ) :=
  (sum_r27 (fun _ r ↦ r) (fun _ ↦ rfl)).trans (by norm_num)

theorem h24_27 : (24 : ℤ) ∣ ∑ δ ∈ (27 : ℕ).divisors, (δ : ℤ) * r27 δ := by
  rw [sum_r27 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem h24'_27 : (24 : ℤ) ∣ ∑ δ ∈ (27 : ℕ).divisors, ((27 / δ : ℕ) : ℤ) * r27 δ := by
  rw [sum_r27 (fun δ r ↦ ((27 / δ : ℕ) : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem he27 : ∑ δ ∈ (27 : ℕ).divisors, (δ : ℤ) * r27 δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_r27 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

/-! ### Character and cusps -/

theorem coprime_of_mem27 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 27) : IsCoprime (27 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (27 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

/-- The character of `η(3τ)²η(9τ)²` is trivial on `Γ₀(27)`. -/
theorem scalar_one27 {d : ℤ} (hd : IsCoprime (27 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (27 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ r27 δ = 1 := by
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have h3 : (kroneckerSym 3 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h9 : (kroneckerSym 9 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  rw [hm, one_mul, prod_r27 (fun δ r ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ r) (fun _ ↦ zpow_zero _)]
  have e3 : ((kroneckerSym ((3 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (2 : ℤ) = (kroneckerSym 3 d : ℂ) ^ 2 := by
    norm_cast
  have e9 : ((kroneckerSym ((9 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (2 : ℤ) =
      (kroneckerSym 9 d : ℂ) ^ 2 := by
    norm_cast
  rw [e3, e9, h3, h9, one_mul]

/-- `η(3τ)²η(9τ)²` has positive order at every cusp. -/
theorem order_pos27 (c : ℤ) : 0 < etaQuotientOrder 27 r27 c := by
  rw [etaQuotientOrder_def,
    sum_r27 (fun δ r ↦ ((Nat.gcd δ c.natAbs : ℚ) ^ 2 * (r : ℚ)) / (24 * (δ : ℚ)))
      (fun _ ↦ by simp)]
  have h : 0 < Nat.gcd 3 c.natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h' : (0 : ℚ) < Nat.gcd 3 c.natAbs := by exact_mod_cast h
  positivity

/-! ### The cusp form -/

/-- **`E27 = η(3τ)²η(9τ)² ∈ S₂(Γ₀(27))`**, the actual element of `SH (Gamma0 27)`. -/
noncomputable def E27 : SH (Gamma0 27) where
  toFun := fun τ : ℍ ↦ etaQuotient 27 r27 τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hk27 h24_27 h24'_27 hγ, scalar_one27 (coprime_of_mem27 hγ),
      one_smul]
  holo' := mdifferentiable_etaQuotient 27 r27
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 27 r27 hk27 γ).mpr (order_pos27 _)

theorem coe_E27 : ⇑E27 = fun τ : ℍ ↦ etaQuotient 27 r27 τ := rfl

/-- The expanded Euler factors `∏ (1 - q³ⁿ)` and `∏ (1 - q⁹ⁿ)`. -/
noncomputable def P3 : PowerSeries ℤ := expand 3 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P9 : PowerSeries ℤ := expand 9 (by norm_num) (pentagonalSeries ℤ)

theorem etaEuler27 : Paper60.etaEulerSeries 27 r27 1 = X ^ 1 * (P3 ^ 2 * P9 ^ 2) := by
  rw [Paper60.etaEulerSeries,
    prod_r27 (fun d r ↦ Paper60.etaEulerFactor d r) (fun δ ↦ by simp [Paper60.etaEulerFactor])]
  simp [Paper60.etaEulerFactor, P3, P9]

theorem represents_jet27 : represents jet27 (X ^ 1 * (P3 ^ 2 * P9 ^ 2)) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 9 (by norm_num)) 9 (by norm_num)) 3 (by norm_num))
    3 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold P3 P9; ring)

/-- **Coefficients of `E27`** through `q¹¹⁶`: those of `q ∏ (1 - q³ⁿ)²(1 - q⁹ⁿ)²`. -/
theorem coeff_E27 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (E27 : ℍ → ℂ)).coeff n = (jet27.getD n 0 : ℂ) := by
  rw [coe_E27, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 27 r27 1 he27, coeff_map,
    etaEuler27, ← represents_jet27 n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_E27 : (qExpansion 1 (E27 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_E27 (by norm_num), jet27_one]
  simp

theorem coeff_thirteen_E27 : (qExpansion 1 (E27 : ℍ → ℂ)).coeff 13 = 5 := by
  rw [coeff_E27 (by norm_num), jet27_thirteen]
  simp

theorem E27_ne_zero : E27 ≠ 0 := by
  intro h
  have h1 := coeff_one_E27
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G27 : Nat.card (𝒮ℒ ⧸ ((Gamma0 27).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 36 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (27 : ℕ) = 3 ^ 3 by norm_num,
    Gamma0_prime_power_index 3 (by norm_num) 3 (by norm_num)]
  norm_num

/-- Sturm bound on `S₂(Γ₀(27))`: coefficients `0, …, 6` determine a form. -/
theorem eq_of_coeff27 (f g : SH (Gamma0 27))
    (h : ∀ n ≤ 6, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G27] at hi
  have hi' : i ≤ 6 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₁₃ E27 = 5 E27`** on the actual `S₂(Γ₀(27))`. -/
theorem T27_E27 : heckeGamma0 27 13 E27 = (5 : ℂ) • E27 := by
  apply eq_of_coeff27
  intro n hn
  rw [← coeffLin_apply 27 n ((5 : ℂ) • E27), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E27 (n := 13 * n) (by omega),
    coeff_E27 (n := n) (by omega), coeff_E27 (n := n / 13) (by omega)]
  have hk := hecke_jet27 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h13
  · simp only [h13, ite_true] at hk
    exact_mod_cast hk
  · simp only [h13, ite_false] at hk
    exact_mod_cast hk

/-- Integer-eigenvalue form, for `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`. -/
theorem T27_E27_int : heckeGamma0 27 13 E27 = (((5 : ℤ)) : ℂ) • E27 := by
  rw [T27_E27]; norm_num

/-- Real-eigenvalue form, for `Hecke720.trace_sq_ge_of_eigen`. -/
theorem T27_E27_real : heckeGamma0 27 13 E27 = (((5 : ℝ)) : ℂ) • E27 := by
  rw [T27_E27]; norm_num

end Paper60.CharacterHeckeWork.Hecke972
