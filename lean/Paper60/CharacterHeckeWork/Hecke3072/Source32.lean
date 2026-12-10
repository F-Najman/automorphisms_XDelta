import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke3072: the level-32 source `η(4τ)²η(8τ)² ∈ S₂(Γ₀(32))` with `T₅ = -2`

* `r32`: the exponent vector of `η(4τ)²η(8τ)²` on the divisors of `32`.
* `E32`: the **actual** element `τ ↦ η(4τ)²η(8τ)²` of `S₂(Γ₀(32)) = SH (Gamma0 32)`:
  trivial character (`etaQuotient_slash_eq_smul`; the scalar is `(4/d)²(8/d)² = 1`), holomorphic,
  and of positive order at every cusp (`order_pos32`).
* `coeff_E32`: its `q`-expansion through `q¹¹⁶` is the kernel-computed jet `jet32` of
  `q ∏ (1 - q⁴ⁿ)² (1 - q⁸ⁿ)²`.
* `T32_E32`: `T₅ E32 = -2 E32` on `S₂(Γ₀(32))`, by Hecke510's `coeff_hecke` and the Sturm bound
  (`[SL₂(ℤ) : Γ₀(32)] = 48`, bound `8`), with the relation checked on `jet32` (`hecke_jet32`).
* `E32_ne_zero`: `a₁(E32) = 1`.

Template: `Hecke640/Source20.lean` (level 20, `ℓ = 3`). -/

namespace Paper60.CharacterHeckeWork.Hecke3072

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_mono
  sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- The jet of `q ∏ (1 - q⁴ⁿ)² (1 - q⁸ⁿ)²` through `q¹¹⁶` (computable). -/
def jet32 : Jet := sparseMul 4 (sparseMul 4 (sparseMul 8 (sparseMul 8 (mono 1))))

/-- The `T₅`-relation `a_{5n} + [5 ∣ n]·5·a_{n/5} = -2 aₙ` through the Sturm bound `8`. -/
def HeckeListT5 (a : List ℤ) : Prop :=
  ∀ n : Fin 9, a.getD (5 * n) 0 + (if 5 ∣ (n : ℕ) then 5 * a.getD (n / 5) 0 else 0) =
    -2 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT5 a) := by unfold HeckeListT5; infer_instance

theorem hecke_jet32 : HeckeListT5 jet32 := by decide +kernel

theorem jet32_one : jet32.getD 1 0 = 1 := by decide +kernel

theorem jet32_five : jet32.getD 5 0 = -2 := by decide +kernel

/-! ### The exponent vector and its sums -/

/-- `η(4τ)²η(8τ)²`: `r₄ = r₈ = 2`, all other `r_δ = 0`. -/
def r32 (δ : ℕ) : ℤ := if δ = 4 ∨ δ = 8 then 2 else 0

theorem four_mem : 4 ∈ (32 : ℕ).divisors := by decide
theorem eight_mem : 8 ∈ (32 : ℕ).divisors := by decide

theorem sum_r32 {β : Type*} [AddCommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 0) :
    ∑ δ ∈ (32 : ℕ).divisors, g δ (r32 δ) = g 4 2 + g 8 2 := by
  rw [Finset.sum_eq_add_of_mem 4 8 four_mem eight_mem (by norm_num)]
  · rfl
  · intro c _ hc
    simp [r32, hc.1, hc.2, hg]

theorem prod_r32 {β : Type*} [CommMonoid β] (g : ℕ → ℤ → β) (hg : ∀ δ, g δ 0 = 1) :
    ∏ δ ∈ (32 : ℕ).divisors, g δ (r32 δ) = g 4 2 * g 8 2 := by
  rw [Finset.prod_eq_mul_of_mem 4 8 four_mem eight_mem (by norm_num)]
  · rfl
  · intro c _ hc
    simp [r32, hc.1, hc.2, hg]

theorem hk32 : ∑ δ ∈ (32 : ℕ).divisors, r32 δ = 2 * (2 : ℤ) :=
  (sum_r32 (fun _ r ↦ r) (fun _ ↦ rfl)).trans (by norm_num)

theorem h24_32 : (24 : ℤ) ∣ ∑ δ ∈ (32 : ℕ).divisors, (δ : ℤ) * r32 δ := by
  rw [sum_r32 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem h24'_32 : (24 : ℤ) ∣ ∑ δ ∈ (32 : ℕ).divisors, ((32 / δ : ℕ) : ℤ) * r32 δ := by
  rw [sum_r32 (fun δ r ↦ ((32 / δ : ℕ) : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

theorem he32 : ∑ δ ∈ (32 : ℕ).divisors, (δ : ℤ) * r32 δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_r32 (fun δ r ↦ (δ : ℤ) * r) (fun _ ↦ mul_zero _)]
  norm_num

/-! ### Character and cusps -/

theorem coprime_of_mem32 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 32) : IsCoprime (32 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (32 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

/-- The character of `η(4τ)²η(8τ)²` is trivial on `Γ₀(32)`. -/
theorem scalar_one32 {d : ℤ} (hd : IsCoprime (32 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (32 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ r32 δ = 1 := by
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have h4 : (kroneckerSym 4 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  have h8 : (kroneckerSym 8 d : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left (by norm_num)))
  rw [hm, one_mul, prod_r32 (fun δ r ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ r) (fun _ ↦ zpow_zero _)]
  have e4 : ((kroneckerSym ((4 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (2 : ℤ) = (kroneckerSym 4 d : ℂ) ^ 2 := by
    norm_cast
  have e8 : ((kroneckerSym ((8 : ℕ) : ℤ) d : ℤ) : ℂ) ^ (2 : ℤ) =
      (kroneckerSym 8 d : ℂ) ^ 2 := by
    norm_cast
  rw [e4, e8, h4, h8, one_mul]

/-- `η(4τ)²η(8τ)²` has positive order at every cusp. -/
theorem order_pos32 (c : ℤ) : 0 < etaQuotientOrder 32 r32 c := by
  rw [etaQuotientOrder_def,
    sum_r32 (fun δ r ↦ ((Nat.gcd δ c.natAbs : ℚ) ^ 2 * (r : ℚ)) / (24 * (δ : ℚ)))
      (fun _ ↦ by simp)]
  have h : 0 < Nat.gcd 4 c.natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have h' : (0 : ℚ) < Nat.gcd 4 c.natAbs := by exact_mod_cast h
  positivity

/-! ### The cusp form -/

/-- **`E32 = η(4τ)²η(8τ)² ∈ S₂(Γ₀(32))`**, the actual element of `SH (Gamma0 32)`. -/
noncomputable def E32 : SH (Gamma0 32) where
  toFun := fun τ : ℍ ↦ etaQuotient 32 r32 τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hk32 h24_32 h24'_32 hγ, scalar_one32 (coprime_of_mem32 hγ),
      one_smul]
  holo' := mdifferentiable_etaQuotient 32 r32
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 32 r32 hk32 γ).mpr (order_pos32 _)

theorem coe_E32 : ⇑E32 = fun τ : ℍ ↦ etaQuotient 32 r32 τ := rfl

/-- The expanded Euler factors `∏ (1 - q⁴ⁿ)` and `∏ (1 - q⁸ⁿ)`. -/
noncomputable def P4 : PowerSeries ℤ := expand 4 (by norm_num) (pentagonalSeries ℤ)
noncomputable def P8 : PowerSeries ℤ := expand 8 (by norm_num) (pentagonalSeries ℤ)

theorem etaEuler32 : Paper60.etaEulerSeries 32 r32 1 = X ^ 1 * (P4 ^ 2 * P8 ^ 2) := by
  rw [Paper60.etaEulerSeries,
    prod_r32 (fun d r ↦ Paper60.etaEulerFactor d r) (fun δ ↦ by simp [Paper60.etaEulerFactor])]
  simp [Paper60.etaEulerFactor, P4, P8]

theorem represents_jet32 : represents jet32 (X ^ 1 * (P4 ^ 2 * P8 ^ 2)) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 1) 8 (by norm_num)) 8 (by norm_num)) 4 (by norm_num))
    4 (by norm_num)
  convert h using 1 <;> first | rfl | (unfold P4 P8; ring)

/-- **Coefficients of `E32`** through `q¹¹⁶`: those of `q ∏ (1 - q⁴ⁿ)²(1 - q⁸ⁿ)²`. -/
theorem coeff_E32 {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (E32 : ℍ → ℂ)).coeff n = (jet32.getD n 0 : ℂ) := by
  rw [coe_E32, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 32 r32 1 he32, coeff_map,
    etaEuler32, ← represents_jet32 n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_E32 : (qExpansion 1 (E32 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_E32 (by norm_num), jet32_one]
  simp

theorem coeff_five_E32 : (qExpansion 1 (E32 : ℍ → ℂ)).coeff 5 = -2 := by
  rw [coeff_E32 (by norm_num), jet32_five]
  simp

theorem E32_ne_zero : E32 ≠ 0 := by
  intro h
  have h1 := coeff_one_E32
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G32 : Nat.card (𝒮ℒ ⧸ ((Gamma0 32).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 48 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (32 : ℕ) = 2 ^ 5 by norm_num,
    Gamma0_prime_power_index 2 (by norm_num) 5 (by norm_num)]
  norm_num

/-- Sturm bound on `S₂(Γ₀(32))`: coefficients `0, …, 8` determine a form. -/
theorem eq_of_coeff32 (f g : SH (Gamma0 32))
    (h : ∀ n ≤ 8, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G32] at hi
  have hi' : i ≤ 8 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₅ E32 = -2 E32`** on the actual `S₂(Γ₀(32))`. -/
theorem T32_E32 : heckeGamma0 32 5 E32 = (-2 : ℂ) • E32 := by
  apply eq_of_coeff32
  intro n hn
  rw [← coeffLin_apply 32 n ((-2 : ℂ) • E32), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E32 (n := 5 * n) (by omega),
    coeff_E32 (n := n) (by omega), coeff_E32 (n := n / 5) (by omega)]
  have hk := hecke_jet32 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h5
  · simp only [h5, ite_true] at hk
    exact_mod_cast hk
  · simp only [h5, ite_false] at hk
    exact_mod_cast hk

/-- Integer-eigenvalue form, for `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`. -/
theorem T32_E32_int : heckeGamma0 32 5 E32 = (((-2 : ℤ)) : ℂ) • E32 := by
  rw [T32_E32]; norm_num

/-- Real-eigenvalue form, for `Hecke720.trace_sq_ge_of_eigen`. -/
theorem T32_E32_real : heckeGamma0 32 5 E32 = (((-2 : ℝ)) : ℂ) • E32 := by
  rw [T32_E32]; norm_num

end Paper60.CharacterHeckeWork.Hecke3072
