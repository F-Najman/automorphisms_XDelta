import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke720: the level-36 source `η(6τ)⁴ ∈ S₂(Γ₀(36))` with `T₇ = -4`

* `r36`: the exponent vector of `η(6τ)⁴` on the divisors of `36`.
* `E36`: the **actual** element `τ ↦ η(6τ)⁴` of `S₂(Γ₀(36)) = SH (Gamma0 36)`:
  trivial character (`etaQuotient_slash_eq_smul`, `(6/d)⁴ = 1`), holomorphic, and of positive
  order at every cusp (`order_pos36`: the order at a cusp `a/c` is `gcd(6,c)²/36 > 0`).
* `coeff_E36`: its `q`-expansion through `q¹¹⁶` is the kernel-computed jet `jet36` of
  `q ∏ (1 - q⁶ⁿ)⁴` (`Paper60.qExpansion_etaQuotient_eq_etaEulerSeries` and Hecke510's certified
  sparse multiplication).
* `T36_E36`: `T₇ E36 = -4 E36` on `S₂(Γ₀(36))`, by Hecke510's `coeff_hecke` and the Sturm bound
  (`[SL₂(ℤ) : Γ₀(36)] = 72`, bound `12`), with the relation checked on `jet36` (`hecke_jet36`).
* `E36_ne_zero`: `a₁(E36) = 1`. -/

namespace Paper60.CharacterHeckeWork.Hecke720

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - q⁶ⁿ)⁴` through `q¹¹⁶` (computable). -/
def jet36 : Jet := sparseMul 6 (sparseMul 6 (sparseMul 6 (sparseMul 6 (mono 1))))

/-- The `T₇`-relation `a_{7n} + [7 ∣ n]·7·a_{n/7} = -4 aₙ` through the Sturm bound `12`. -/
def HeckeListM4 (a : List ℤ) : Prop :=
  ∀ n : Fin 13, a.getD (7 * n) 0 + (if 7 ∣ (n : ℕ) then 7 * a.getD (n / 7) 0 else 0) =
    -4 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListM4 a) := by unfold HeckeListM4; infer_instance

theorem hecke_jet36 : HeckeListM4 jet36 := by decide +kernel

theorem jet36_one : jet36.getD 1 0 = 1 := by decide +kernel

theorem jet36_seven : jet36.getD 7 0 = -4 := by decide +kernel

/-! ### The exponent vector and its sums -/

/-- `η(6τ)⁴`: `r₆ = 4`, all other `r_δ = 0`. -/
def r36 (δ : ℕ) : ℤ := if δ = 6 then 4 else 0

theorem six_mem : 6 ∈ (36 : ℕ).divisors := by decide

theorem sum_r36 {β : Type*} [AddCommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 0) :
    ∑ δ ∈ (36 : ℕ).divisors, g δ (r36 δ) = g 6 4 := by
  rw [Finset.sum_eq_single_of_mem 6 six_mem]
  · rfl
  · intro b _ hb
    simp [r36, hb, hg]

theorem prod_r36 {β : Type*} [CommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 1) :
    ∏ δ ∈ (36 : ℕ).divisors, g δ (r36 δ) = g 6 4 := by
  rw [Finset.prod_eq_single_of_mem 6 six_mem]
  · rfl
  · intro b _ hb
    simp [r36, hb, hg]

theorem hk36 : ∑ δ ∈ (36 : ℕ).divisors, r36 δ = 2 * (2 : ℤ) :=
  (sum_r36 (fun _ r ↦ r) (fun _ ↦ rfl)).trans (by norm_num)

theorem h24_36 : (24 : ℤ) ∣ ∑ δ ∈ (36 : ℕ).divisors, (δ : ℤ) * r36 δ := by
  rw [sum_r36 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem h24'_36 : (24 : ℤ) ∣ ∑ δ ∈ (36 : ℕ).divisors, ((36 / δ : ℕ) : ℤ) * r36 δ := by
  rw [sum_r36 (fun δ r ↦ ((36 / δ : ℕ) : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem he36 : ∑ δ ∈ (36 : ℕ).divisors, (δ : ℤ) * r36 δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_r36 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

/-! ### Character and cusps -/

theorem coprime_of_mem36 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 36) : IsCoprime (36 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (36 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

/-- The character of `η(6τ)⁴` is trivial on `Γ₀(36)`. -/
theorem scalar_one36 {d : ℤ} (hd : IsCoprime (36 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (36 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ r36 δ = 1 := by
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have h6 : (kroneckerSym 6 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  rw [hm, one_mul, prod_r36 (fun δ r ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ r) (fun _ ↦ zpow_zero _)]
  have h4 : ((kroneckerSym ((6 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (4 : ℤ) =
      ((kroneckerSym 6 d : ℂ) ^ 2) ^ 2 := by
    rw [← pow_mul]
    norm_cast
  rw [h4, h6, one_pow]

/-- `η(6τ)⁴` has positive order at every cusp. -/
theorem order_pos36 (c : ℤ) : 0 < etaQuotientOrder 36 r36 c := by
  rw [etaQuotientOrder_def,
    sum_r36 (fun δ r ↦ ((Nat.gcd δ c.natAbs : ℚ) ^ 2 * (r : ℚ)) / (24 * (δ : ℚ)))
      (fun _ ↦ by simp)]
  have h : 0 < Nat.gcd 6 c.natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h' : (0 : ℚ) < Nat.gcd 6 c.natAbs := by exact_mod_cast h
  positivity

/-! ### The cusp form -/

/-- **`E36 = η(6τ)⁴ ∈ S₂(Γ₀(36))`**, the actual element of `SH (Gamma0 36)`. -/
noncomputable def E36 : SH (Gamma0 36) where
  toFun := fun τ : ℍ ↦ etaQuotient 36 r36 τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hk36 h24_36 h24'_36 hγ, scalar_one36 (coprime_of_mem36 hγ),
      one_smul]
  holo' := mdifferentiable_etaQuotient 36 r36
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 36 r36 hk36 γ).mpr (order_pos36 _)

theorem coe_E36 : ⇑E36 = fun τ : ℍ ↦ etaQuotient 36 r36 τ := rfl

/-- The expanded Euler factor `∏ (1 - q⁶ⁿ)`. -/
noncomputable def P6 : PowerSeries ℤ := expand 6 (by norm_num) (pentagonalSeries ℤ)

theorem etaEuler36 : Paper60.etaEulerSeries 36 r36 1 = X ^ 1 * P6 ^ 4 := by
  rw [Paper60.etaEulerSeries,
    prod_r36 (fun d r ↦ Paper60.etaEulerFactor d r) (fun δ ↦ by simp [Paper60.etaEulerFactor])]
  simp [Paper60.etaEulerFactor, P6]

theorem represents_jet36 : represents jet36 (X ^ 1 * P6 ^ 4) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 6 (by norm_num)) 6 (by norm_num)) 6 (by norm_num))
    6 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold P6; ring)

/-- **Coefficients of `E36`** through `q¹¹⁶`: those of `q ∏ (1 - q⁶ⁿ)⁴`, i.e. `jet36`. -/
theorem coeff_E36 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (E36 : ℍ → ℂ)).coeff n = (jet36.getD n 0 : ℂ) := by
  rw [coe_E36, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 36 r36 1 he36, coeff_map,
    etaEuler36, ← represents_jet36 n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_E36 : (qExpansion 1 (E36 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_E36 (by norm_num), jet36_one]
  simp

theorem coeff_seven_E36 : (qExpansion 1 (E36 : ℍ → ℂ)).coeff 7 = -4 := by
  rw [coeff_E36 (by norm_num), jet36_seven]
  simp

theorem E36_ne_zero : E36 ≠ 0 := by
  intro h
  have h1 := coeff_one_E36
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G36 : Nat.card (𝒮ℒ ⧸ ((Gamma0 36).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 72 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (36 : ℕ) = 4 * 3 ^ 2 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), Gamma0_four_index,
    Gamma0_prime_power_index 3 (by norm_num) 2 (by norm_num)]
  norm_num

/-- Sturm bound on `S₂(Γ₀(36))`: coefficients `0, …, 12` determine a form. -/
theorem eq_of_coeff36 (f g : SH (Gamma0 36))
    (h : ∀ n ≤ 12, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G36] at hi
  have hi' : i ≤ 12 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₇ E36 = -4 E36`** on the actual `S₂(Γ₀(36))`. -/
theorem T36_E36 : heckeGamma0 36 7 E36 = (-4 : ℂ) • E36 := by
  apply eq_of_coeff36
  intro n hn
  rw [← coeffLin_apply 36 n ((-4 : ℂ) • E36), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E36 (n := 7 * n) (by omega),
    coeff_E36 (n := n) (by omega), coeff_E36 (n := n / 7) (by omega)]
  have hk := hecke_jet36 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h7
  · simp only [h7, ite_true] at hk
    exact_mod_cast hk
  · simp only [h7, ite_false] at hk
    exact_mod_cast hk

end Paper60.CharacterHeckeWork.Hecke720
