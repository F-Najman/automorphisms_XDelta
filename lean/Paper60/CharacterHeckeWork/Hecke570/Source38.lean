import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke570: a `T₇`-stable plane in `S₂(Γ₀(38))` with eigenvalues `3` and `-1`

* `EA = η(2τ)³η(19τ)³ / (η(τ)η(38τ))` and `EB = η(τ)³η(38τ)³ / (η(2τ)η(19τ))` are **actual**
  elements of `S₂(Γ₀(38)) = SH (Gamma0 38)`:
  * weight `2` (`Σ r = 4`);
  * Ligozat: `Σ δ r_δ = 24` resp. `96`, `Σ (38/δ) r_δ = 24` resp. `96`;
  * trivial character: the Kronecker scalar is `(1/d)⁻¹(2/d)³(19/d)³(38/d)⁻¹` resp.
    `(1/d)³(2/d)⁻¹(19/d)⁻¹(38/d)³`, both `= 1` since `(38/d) = (2/d)(19/d)` and `(2/d), (19/d) = ±1`;
  * positive order at every cusp (checked at the four divisors of `38`).
* `EA = q + q² - q³ - q⁵ - 2q⁶ + q⁷ - …`, `EB = q⁴ - 3q⁵ + q⁶ + 2q⁷ + …`. Their jets through
  `q¹¹⁶` are literal lists, each certified by one kernel check (`checkA`, `checkB`: multiplying back
  by the two denominator Euler factors gives the computed numerator jet).
* `T7_fPlus : T₇ (EA + EB) = 3 (EA + EB)` and `T7_fMinus : T₇ (EA - EB) = -(EA - EB)` on
  `S₂(Γ₀(38))`, from the Sturm bound (`[SL₂(ℤ):Γ₀(38)] = 60`, bound `10`), Hecke510's
  `coeff_hecke` (`7 ∤ 38`) and kernel list checks through `q⁷⁰`.
* `fPlus_ne_zero`, `fMinus_ne_zero`: `a₁ = 1`.

The search that found `EA`, `EB` (`Scratch.lean`, unverified `#eval`) is a guide only. -/

namespace Paper60.CharacterHeckeWork.Hecke570

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (represents represents_sparseMul represents_sparseDiv
  represents_mono sparseMul mono L L_eq Jet coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- Numerator jet of `EA`: `q ∏ (1-q²ⁿ)³(1-q¹⁹ⁿ)³` through `q¹¹⁶`. -/
def baseA : Jet := sparseMul 2 (sparseMul 2 (sparseMul 2 (sparseMul 19 (sparseMul 19
  (sparseMul 19 (mono 1))))))

/-- Numerator jet of `EB`: `q⁴ ∏ (1-qⁿ)³(1-q³⁸ⁿ)³` through `q¹¹⁶`. -/
def baseB : Jet := sparseMul 1 (sparseMul 1 (sparseMul 1 (sparseMul 38 (sparseMul 38
  (sparseMul 38 (mono 4))))))

/-- The jet of `EA` through `q¹¹⁶` (literal; certified by `checkA`). -/
def jetA : Jet := [0, 1, 1, -1, 0, -1, -2, 1, -1, -1, 0, 1, 1, -1, 1, 0, 2, 1, 0, 0, -4, -1, 4, 0,
  2, 6, -4, 3, 2, 1, -2, -6, 3, -4, -1, -7, -2, 0, 0, 4, -6, -6, 0, 3, -2, 5, -1, 3, -3, -2, 9, 1,
  3, 3, 6, -1, 3, 0, 0, 7, 6, -1, -6, -3, -2, -2, -4, 1, 4, 1, -8, 2, -2, 1, 0, -9, -1, 3, 5, -4,
  2, -3, -8, 0, -3, -9, 0, 0, -2, 2, 6, -1, 0, 6, 2, 3, -6, 0, -2, 1, 2, 6, 2, 4, 4, 8, 8, -11, -1,
  -11, 2, 0, 0, 10, -1, 2, -5]

/-- The jet of `EB` through `q¹¹⁶` (literal; certified by `checkB`). -/
def jetB : Jet := [0, 0, 0, 0, 1, -3, 1, 2, 2, -1, -4, 1, -2, 0, 2, 4, -1, 2, -2, -1, 0, -2, -2, -1,
  -3, 5, 3, 2, 1, -6, 6, -2, -2, 2, 4, -5, 0, -2, -1, -3, 2, -2, -3, 1, 4, 3, 0, 5, 2, 4, 2, -4, -4,
  -4, -1, -7, 0, 1, -5, 8, -2, 3, -2, -3, 3, 6, 2, 2, -1, 0, -4, 0, 0, 8, -2, -2, 0, 3, -4, -6, -6,
  4, 0, -6, 0, -3, 4, 5, 4, -2, 2, -2, -1, 2, 6, 1, 5, -2, 4, -5, 9, -4, -5, -10, -5, 4, -9, 4, 6,
  -4, -10, 2, 3, 4, 2, 2, 0]

set_option maxRecDepth 100000 in
/-- **Certificate for `jetA`**: multiplying it by `∏(1-qⁿ)(1-q³⁸ⁿ)` gives `baseA`. -/
theorem checkA : sparseMul 38 (sparseMul 1 jetA) = baseA := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Certificate for `jetB`**: multiplying it by `∏(1-q²ⁿ)(1-q¹⁹ⁿ)` gives `baseB`. -/
theorem checkB : sparseMul 19 (sparseMul 2 jetB) = baseB := by
  decide +kernel

/-- The `T₇`-relation `b_{7n} + [7 ∣ n]·7·b_{n/7} = c·bₙ` for `b = a + s·a'`, `n ≤ 10`. -/
def HeckeListT7 (s c : ℤ) (a a' : List ℤ) : Prop :=
  ∀ n : Fin 11, (a.getD (7 * n) 0 + s * a'.getD (7 * n) 0) +
      (if 7 ∣ (n : ℕ) then 7 * (a.getD (n / 7) 0 + s * a'.getD (n / 7) 0) else 0) =
    c * (a.getD n 0 + s * a'.getD n 0)

instance (s c : ℤ) (a a' : List ℤ) : Decidable (HeckeListT7 s c a a') := by
  unfold HeckeListT7; infer_instance

/-- `T₇ (EA + EB) = 3 (EA + EB)` on coefficients. -/
theorem hecke7_plus : HeckeListT7 1 3 jetA jetB := by decide +kernel

/-- `T₇ (EA - EB) = -(EA - EB)` on coefficients. -/
theorem hecke7_minus : HeckeListT7 (-1) (-1) jetA jetB := by decide +kernel

theorem jetA_one : jetA.getD 1 0 = 1 := by decide +kernel

theorem jetB_one : jetB.getD 1 0 = 0 := by decide +kernel

theorem jetA_seven : jetA.getD 7 0 = 1 := by decide +kernel

theorem jetB_seven : jetB.getD 7 0 = 2 := by decide +kernel

/-! ### Divisors of 38 and the exponent vectors -/

theorem divisors38 : (38 : ℕ).divisors = {1, 2, 19, 38} := by decide

theorem sum_div38 {β : Type*} [AddCommMonoid β] (g : ℕ → β) :
    ∑ δ ∈ (38 : ℕ).divisors, g δ = g 1 + (g 2 + (g 19 + g 38)) := by
  rw [divisors38]
  simp

theorem prod_div38 {β : Type*} [CommMonoid β] (g : ℕ → β) :
    ∏ δ ∈ (38 : ℕ).divisors, g δ = g 1 * (g 2 * (g 19 * g 38)) := by
  rw [divisors38]
  simp

/-- `η(2τ)³η(19τ)³ / (η(τ)η(38τ))`. -/
def rA (δ : ℕ) : ℤ := if δ = 1 then -1 else if δ = 2 then 3 else if δ = 19 then 3 else
  if δ = 38 then -1 else 0

/-- `η(τ)³η(38τ)³ / (η(2τ)η(19τ))`. -/
def rB (δ : ℕ) : ℤ := if δ = 1 then 3 else if δ = 2 then -1 else if δ = 19 then -1 else
  if δ = 38 then 3 else 0

theorem hkA : ∑ δ ∈ (38 : ℕ).divisors, rA δ = 2 * (2 : ℤ) := by
  rw [sum_div38]; simp [rA]

theorem hkB : ∑ δ ∈ (38 : ℕ).divisors, rB δ = 2 * (2 : ℤ) := by
  rw [sum_div38]; simp [rB]

theorem heA : ∑ δ ∈ (38 : ℕ).divisors, (δ : ℤ) * rA δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_div38]; simp [rA]

theorem heB : ∑ δ ∈ (38 : ℕ).divisors, (δ : ℤ) * rB δ = 24 * ((4 : ℕ) : ℤ) := by
  rw [sum_div38]; simp [rB]

theorem h24A : (24 : ℤ) ∣ ∑ δ ∈ (38 : ℕ).divisors, (δ : ℤ) * rA δ := by
  rw [heA]; exact dvd_mul_right _ _

theorem h24B : (24 : ℤ) ∣ ∑ δ ∈ (38 : ℕ).divisors, (δ : ℤ) * rB δ := by
  rw [heB]; exact dvd_mul_right _ _

theorem h24'A : (24 : ℤ) ∣ ∑ δ ∈ (38 : ℕ).divisors, ((38 / δ : ℕ) : ℤ) * rA δ := by
  rw [sum_div38]; simp [rA]

theorem h24'B : (24 : ℤ) ∣ ∑ δ ∈ (38 : ℕ).divisors, ((38 / δ : ℕ) : ℤ) * rB δ := by
  rw [sum_div38]; simp [rB]

/-! ### Character and cusps -/

theorem coprime_of_mem38 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 38) : IsCoprime (38 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (38 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

theorem kron_sq38 {a d : ℤ} (ha : a ∣ 38) (hd : IsCoprime (38 : ℤ) d) :
    (kroneckerSym a d : ℂ) ^ 2 = 1 :=
  sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left ha))

theorem kron_mul38 {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (d : ℤ) :
    (kroneckerSym (a * a') d : ℂ) = kroneckerSym a d * kroneckerSym a' d := by
  rw [kroneckerSym_mul_left ha ha', Int.cast_mul]

theorem kron_neg_one_sq38 (d : ℤ) : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
  rw [zpow_two, ← sq]
  exact sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)

/-- `(1/d) = 1` and `(38/d) = (2/d)(19/d)` for `d` prime to `38`. -/
theorem kron38_values {d : ℤ} (hd : IsCoprime (38 : ℤ) d) :
    (kroneckerSym 1 d : ℂ) = 1 ∧
    (kroneckerSym 38 d : ℂ) = kroneckerSym 2 d * kroneckerSym 19 d := by
  have h1 : (kroneckerSym 1 d : ℂ) = 1 := by
    have := kron_sq38 (a := 1) (by norm_num) hd
    have h1' : (kroneckerSym 1 d : ℂ) = (kroneckerSym (1 * 1) d : ℂ) := by norm_num
    rw [kron_mul38 (by norm_num) (by norm_num), ← sq, this] at h1'
    exact h1'
  refine ⟨h1, ?_⟩
  rw [← kron_mul38 (by norm_num) (by norm_num)]; norm_num

/-- `x² = 1` gives `x = ±1`. -/
theorem eq_one_or_neg_one_of_sq38 {x : ℂ} (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 :=
  mul_self_eq_one_iff.mp (by rw [← sq]; exact hx)

/-- The character of `EA` is trivial on `Γ₀(38)`. -/
theorem scalar_oneA {d : ℤ} (hd : IsCoprime (38 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (38 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rA δ = 1 := by
  obtain ⟨h1, h38⟩ := kron38_values hd
  have h2 := kron_sq38 (a := 2) (by norm_num) hd
  have h19 := kron_sq38 (a := 19) (by norm_num) hd
  rw [kron_neg_one_sq38, one_mul, prod_div38]
  simp only [rA]
  norm_num
  rw [h38]
  rcases eq_one_or_neg_one_of_sq38 h2 with e2 | e2 <;>
  rcases eq_one_or_neg_one_of_sq38 h19 with e19 | e19 <;>
  · rw [e2, e19]; norm_num

/-- The character of `EB` is trivial on `Γ₀(38)`. -/
theorem scalar_oneB {d : ℤ} (hd : IsCoprime (38 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (38 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rB δ = 1 := by
  obtain ⟨h1, h38⟩ := kron38_values hd
  have h2 := kron_sq38 (a := 2) (by norm_num) hd
  have h19 := kron_sq38 (a := 19) (by norm_num) hd
  rw [kron_neg_one_sq38, one_mul, prod_div38]
  simp only [rB]
  norm_num
  rw [h38]
  rcases eq_one_or_neg_one_of_sq38 h2 with e2 | e2 <;>
  rcases eq_one_or_neg_one_of_sq38 h19 with e19 | e19 <;>
  · rw [e2, e19]; norm_num

/-- Positivity of the order at every cusp, reduced to the four divisors of `38`. -/
theorem order_pos_of_divisors38 {r : ℕ → ℤ}
    (h : ∀ g ∈ (38 : ℕ).divisors, 0 < etaQuotientOrder 38 r g) (c : ℤ) :
    0 < etaQuotientOrder 38 r c :=
  (forall_etaQuotientOrder_iff 38 r (p := fun x ↦ 0 < x)).mpr h c

theorem order_posA (c : ℤ) : 0 < etaQuotientOrder 38 rA c := by
  refine order_pos_of_divisors38 (fun g hg ↦ ?_) c
  rw [divisors38] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    (rw [etaQuotientOrder_def, sum_div38]; simp [rA]; norm_num)

theorem order_posB (c : ℤ) : 0 < etaQuotientOrder 38 rB c := by
  refine order_pos_of_divisors38 (fun g hg ↦ ?_) c
  rw [divisors38] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    (rw [etaQuotientOrder_def, sum_div38]; simp [rB]; norm_num)

/-! ### The cusp forms -/

/-- **`EA = η(2τ)³η(19τ)³ / (η(τ)η(38τ)) ∈ S₂(Γ₀(38))`**. -/
noncomputable def EA : SH (Gamma0 38) where
  toFun := fun τ : ℍ ↦ etaQuotient 38 rA τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkA h24A h24'A hγ, scalar_oneA (coprime_of_mem38 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 38 rA
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 38 rA hkA γ).mpr (order_posA _)

/-- **`EB = η(τ)³η(38τ)³ / (η(2τ)η(19τ)) ∈ S₂(Γ₀(38))`**. -/
noncomputable def EB : SH (Gamma0 38) where
  toFun := fun τ : ℍ ↦ etaQuotient 38 rB τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkB h24B h24'B hγ, scalar_oneB (coprime_of_mem38 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 38 rB
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 38 rB hkB γ).mpr (order_posB _)

theorem coe_EA : ⇑EA = fun τ : ℍ ↦ etaQuotient 38 rA τ := rfl
theorem coe_EB : ⇑EB = fun τ : ℍ ↦ etaQuotient 38 rB τ := rfl

/-! ### `q`-expansions through `q¹¹⁶` -/

theorem represents_baseA : represents baseA
    (expand 2 (by norm_num) (pentagonalSeries ℤ) * (expand 2 (by norm_num) (pentagonalSeries ℤ) *
    (expand 2 (by norm_num) (pentagonalSeries ℤ) * (expand 19 (by norm_num) (pentagonalSeries ℤ) *
    (expand 19 (by norm_num) (pentagonalSeries ℤ) * (expand 19 (by norm_num) (pentagonalSeries ℤ) *
    X ^ 1)))))) :=
  represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_sparseMul (represents_mono 1) 19 _) 19 _) 19 _) 2 _) 2 _) 2 _

theorem represents_baseB : represents baseB
    (expand 1 (by norm_num) (pentagonalSeries ℤ) * (expand 1 (by norm_num) (pentagonalSeries ℤ) *
    (expand 1 (by norm_num) (pentagonalSeries ℤ) * (expand 38 (by norm_num) (pentagonalSeries ℤ) *
    (expand 38 (by norm_num) (pentagonalSeries ℤ) * (expand 38 (by norm_num) (pentagonalSeries ℤ) *
    X ^ 4)))))) :=
  represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_sparseMul (represents_mono 4) 38 _) 38 _) 38 _) 1 _) 1 _) 1 _

/-- `jetA` is the integral Euler series of `EA` through `q¹¹⁶`. -/
theorem represents_jetA : represents jetA (Paper60.etaEulerSeries 38 rA 1) := by
  have h1 := represents_sparseDiv (d := 38) (by norm_num) represents_baseA checkA
  have h2 := represents_sparseDiv (d := 1) (by norm_num) (b := jetA) h1 rfl
  convert h2 using 1
  rw [Paper60.etaEulerSeries, prod_div38]
  simp [Paper60.etaEulerFactor, rA]
  ring

/-- `jetB` is the integral Euler series of `EB` through `q¹¹⁶`. -/
theorem represents_jetB : represents jetB (Paper60.etaEulerSeries 38 rB 4) := by
  have h1 := represents_sparseDiv (d := 19) (by norm_num) represents_baseB checkB
  have h2 := represents_sparseDiv (d := 2) (by norm_num) (b := jetB) h1 rfl
  convert h2 using 1
  rw [Paper60.etaEulerSeries, prod_div38]
  simp [Paper60.etaEulerFactor, rB]
  ring

theorem coeff_EA {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (EA : ℍ → ℂ)).coeff n = (jetA.getD n 0 : ℂ) := by
  rw [coe_EA, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 38 rA 1 heA, coeff_map,
    ← represents_jetA n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_EB {n : ℕ} (hn : n < 117) :
    (qExpansion 1 (EB : ℍ → ℂ)).coeff n = (jetB.getD n 0 : ℂ) := by
  rw [coe_EB, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 38 rB 4 heB, coeff_map,
    ← represents_jetB n (by rw [L_eq]; exact hn)]
  simp

/-! ### The two forms `EA ± EB` -/

/-- `fPlus = EA + EB` (the `T₇`-eigenvalue `3` form). -/
noncomputable def fPlus : SH (Gamma0 38) := EA + EB

/-- `fMinus = EA - EB` (the `T₇`-eigenvalue `-1` form). -/
noncomputable def fMinus : SH (Gamma0 38) := EA - EB

/-- Coefficients of `EA + s·EB` through `q¹¹⁶`. -/
theorem coeff_comb (s : ℤ) {n : ℕ} (hn : n < 117) :
    (qExpansion 1 ((EA + (s : ℂ) • EB : SH (Gamma0 38)) : ℍ → ℂ)).coeff n =
      ((jetA.getD n 0 + s * jetB.getD n 0 : ℤ) : ℂ) := by
  rw [← coeffLin_apply, map_add, map_smul, coeffLin_apply, coeffLin_apply, coeff_EA hn,
    coeff_EB hn, smul_eq_mul]
  push_cast
  ring

theorem fPlus_eq : fPlus = EA + ((1 : ℤ) : ℂ) • EB := by
  rw [fPlus]; simp

theorem fMinus_eq : fMinus = EA + ((-1 : ℤ) : ℂ) • EB := by
  rw [fMinus]; simp [sub_eq_add_neg]

theorem coeff_one_fPlus : (qExpansion 1 (fPlus : ℍ → ℂ)).coeff 1 = 1 := by
  rw [fPlus_eq, coeff_comb 1 (by norm_num), jetA_one, jetB_one]
  simp

theorem coeff_one_fMinus : (qExpansion 1 (fMinus : ℍ → ℂ)).coeff 1 = 1 := by
  rw [fMinus_eq, coeff_comb (-1) (by norm_num), jetA_one, jetB_one]
  simp

theorem coeff_seven_fPlus : (qExpansion 1 (fPlus : ℍ → ℂ)).coeff 7 = 3 := by
  rw [fPlus_eq, coeff_comb 1 (by norm_num), jetA_seven, jetB_seven]
  norm_num

theorem coeff_seven_fMinus : (qExpansion 1 (fMinus : ℍ → ℂ)).coeff 7 = -1 := by
  rw [fMinus_eq, coeff_comb (-1) (by norm_num), jetA_seven, jetB_seven]
  norm_num

theorem fPlus_ne_zero : fPlus ≠ 0 := by
  intro h
  have h1 := coeff_one_fPlus
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

theorem fMinus_ne_zero : fMinus ≠ 0 := by
  intro h
  have h1 := coeff_one_fMinus
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the `T₇`-relations -/

theorem index_G38 : Nat.card (𝒮ℒ ⧸ ((Gamma0 38).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 60 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (38 : ℕ) = 2 * 19 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), Gamma0_prime_index 2 (by norm_num),
    Gamma0_prime_index 19 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(38))`: coefficients `0, …, 10` determine a form. -/
theorem eq_of_coeff38 (f g : SH (Gamma0 38))
    (h : ∀ n ≤ 10, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G38] at hi
  have hi' : i ≤ 10 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- Generic eigen-relation for `EA + s·EB` from a kernel list check. -/
theorem T7_comb {s c : ℤ} (hk : HeckeListT7 s c jetA jetB) :
    heckeGamma0 38 7 (EA + (s : ℂ) • EB) = (c : ℂ) • (EA + (s : ℂ) • EB) := by
  apply eq_of_coeff38
  intro n hn
  rw [← coeffLin_apply 38 n ((c : ℂ) • _), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_comb s (n := 7 * n) (by omega),
    coeff_comb s (n := n) (by omega), coeff_comb s (n := n / 7) (by omega)]
  have hk' := hk ⟨n, by omega⟩
  simp only at hk'
  split_ifs with h7
  · simp only [h7, ite_true] at hk'
    exact_mod_cast hk'
  · simp only [h7, ite_false] at hk'
    exact_mod_cast hk'

/-- **`T₇ fPlus = 3 · fPlus`** on the actual `S₂(Γ₀(38))`. -/
theorem T7_fPlus : heckeGamma0 38 7 fPlus = (3 : ℂ) • fPlus := by
  rw [fPlus_eq, T7_comb hecke7_plus]
  norm_num

/-- **`T₇ fMinus = -fMinus`** on the actual `S₂(Γ₀(38))`. -/
theorem T7_fMinus : heckeGamma0 38 7 fMinus = (-1 : ℂ) • fMinus := by
  rw [fMinus_eq, T7_comb hecke7_minus]
  norm_num

theorem T7_fPlus_real : heckeGamma0 38 7 fPlus = ((3 : ℝ) : ℂ) • fPlus := by
  rw [T7_fPlus]; norm_num

theorem T7_fMinus_real : heckeGamma0 38 7 fMinus = ((-1 : ℝ) : ℂ) • fMinus := by
  rw [T7_fMinus]; norm_num

end Paper60.CharacterHeckeWork.Hecke570
