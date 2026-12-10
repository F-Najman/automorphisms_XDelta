import Paper60.CharacterHeckeWork.Hecke504.Jet210

/-! # Stage Hecke504: a form `F42 ∈ S₂(Γ₀(42))` with `T₁₃ F42 = 6 F42`

* `EA = η(2τ)²η(3τ)²η(14τ)²η(21τ)² / (η(τ)η(6τ)η(7τ)η(42τ))` and
  `EB = η(τ)²η(6τ)²η(7τ)²η(42τ)² / (η(2τ)η(3τ)η(14τ)η(21τ))` are **actual** elements of
  `S₂(Γ₀(42)) = SH (Gamma0 42)`:
  * weight `2` (`Σ r = 4`);
  * Ligozat congruences: `Σ δ r_δ = 24` resp. `72`, `Σ (42/δ) r_δ = 24` resp. `72`;
  * trivial character: the Kronecker scalars are `(2/d)²(3/d)²(7/d)² = 1`;
  * positive order at every cusp (checked at the eight divisors of `42`).
* `F42 = EA - EB = q + q² - q³ + q⁴ - 2q⁵ - q⁶ - q⁷ + q⁸ + q⁹ - 2q¹⁰ - 4q¹¹ - q¹² + 6q¹³ + …`.
  The jets `jetA`, `jetB` through `q²⁰⁹` are literal lists, certified by **one** kernel check
  each: multiplying back by the four denominator Euler factors gives the (computed) numerator jet
  (`checkA`, `checkB`).
* `T13_F42`: `T₁₃ F42 = 6 F42` on `S₂(Γ₀(42))`, from the Sturm bound (`[SL₂(ℤ):Γ₀(42)] = 96`,
  bound `16`), Hecke510's `coeff_hecke`, and the relation `b_{13n} + [13 ∣ n]·13·b_{n/13} = 6 bₙ`
  for `n ≤ 16` (coefficients through `q²⁰⁸`, `hecke13_jet42`, `decide +kernel`).

The search that found `EA`, `EB` (`Scratch.lean`, unverified `#eval`) and the PARI value
`a₁₃(42a) = 6` are guides only; only the proved eigen-relation is used. -/

namespace Paper60.CharacterHeckeWork.Hecke504

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- Numerator jet of `EA`: `q ∏ (1-q²ⁿ)²(1-q³ⁿ)²(1-q¹⁴ⁿ)²(1-q²¹ⁿ)²` through `q²⁰⁹`. -/
def baseA : Jet := sparseMul 2 (sparseMul 2 (sparseMul 3 (sparseMul 3 (sparseMul 14 (sparseMul 14
  (sparseMul 21 (sparseMul 21 (mono 1))))))))

/-- Numerator jet of `EB`: `q³ ∏ (1-qⁿ)²(1-q⁶ⁿ)²(1-q⁷ⁿ)²(1-q⁴²ⁿ)²` through `q²⁰⁹`. -/
def baseB : Jet := sparseMul 1 (sparseMul 1 (sparseMul 6 (sparseMul 6 (sparseMul 7 (sparseMul 7
  (sparseMul 42 (sparseMul 42 (mono 3))))))))

/-- The jet of `EA` through `q²⁰⁹` (literal; certified by `checkA`). -/
def jetA : Jet := [0, 1, 1, 0, -1, -2, 0, -1, 1, 1, -2, 0, -2, 2, -1, 0, 3, -2, 1, 0, 2, 0, 0, 4,
  0, -1, 2, 0, 1, -2, 0, 0, -3, 4, -2, 2, -1, -2, 0, -4, -2, -2, 0, -4, -8, -2, 4, 0, 2, 1, -1, -4,
  6, 6, 0, 0, -1, 4, -2, 8, 4, 2, 0, -1, -1, -4, 4, 4, 10, -4, 2, 4, 1, 2, -2, 0, -8, 0, -4, -8,
  -6, 1, -2, -8, 2, 4, -4, 0, 0, -10, -2, -2, 4, 0, 0, 0, -4, 2, 1, 0, 1, 6, -4, 8, 2, 0, 6, 8, -2,
  -10, 0, 8, -3, -14, 4, -8, 2, 2, 8, 2, 0, 5, 2, 4, 0, 12, -1, 0, 9, 0, -4, -8, -4, 0, 4, 0, -2, 2,
  -4, 8, -2, 0, 4, -16, 3, 4, 2, 0, -14, 6, 0, 0, 0, -2, 0, 0, 0, -6, -8, 0, 6, -4, 1, 12, -6, -8,
  -8, -8, 0, 7, 4, 0, 4, 6, 0, 1, 8, 4, -10, -8, 2, -22, -2, -4, 4, 4, 0, -16, 0, 0, 0, -4, -2, 2,
  2, 8, -1, 6, 0, 16, -1, 0, 6, 2, 8, 4, 8, 4, -2, 16]

/-- The jet of `EB` through `q²⁰⁹` (literal; certified by `checkB`). -/
def jetB : Jet := [0, 0, 0, 1, -2, 0, 1, 0, 0, 0, 0, 4, -1, -4, 0, -2, 2, -4, 0, 4, 4, -1, 4, -4,
  1, 0, -4, 1, 2, 0, -2, 0, -4, 0, -4, 0, -2, 8, 4, 2, 0, 4, -1, 0, -4, 0, -4, 0, 3, 0, 0, -2, 0, 0,
  1, -8, 0, 0, 0, 4, 2, -4, 0, 0, -2, 8, 0, 0, 8, 4, 0, -4, 0, -8, 8, -1, -4, -4, 2, -8, -4, 0, 4,
  -4, 1, 8, 0, -2, 4, -4, 0, 4, -4, 0, 0, -8, -3, 16, 0, 4, 2, 8, -2, 0, -4, 2, 0, -4, -1, -8, -8,
  -2, -2, 0, 0, 8, 4, -4, 4, 4, -2, 0, -4, -2, 0, 0, 0, 0, 8, -4, 8, 12, -8, -4, 0, -2, -4, -8, 4,
  4, -4, 0, -4, 8, 2, 0, -8, 1, -4, 0, -1, 8, 4, -4, -4, 0, 6, 4, -8, 6, 8, 4, 0, -8, 0, 0, -4, 0,
  -1, -16, 8, 4, 8, -16, -2, 0, 12, 8, -4, 4, 4, -4, 4, 2, -4, -16, 0, -8, 0, -1, -8, -4, -1, 0, 16,
  -4, -2, 16, 4, 8, 0, 4, 8, 0, 10, -8, 0, -4, -8, 0]

set_option maxRecDepth 100000 in
/-- **Certificate for `jetA`**: multiplying it by `∏(1-qⁿ)(1-q⁶ⁿ)(1-q⁷ⁿ)(1-q⁴²ⁿ)` gives `baseA`. -/
theorem checkA : sparseMul 42 (sparseMul 7 (sparseMul 6 (sparseMul 1 jetA))) = baseA := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Certificate for `jetB`**: multiplying it by `∏(1-q²ⁿ)(1-q³ⁿ)(1-q¹⁴ⁿ)(1-q²¹ⁿ)` gives `baseB`. -/
theorem checkB : sparseMul 21 (sparseMul 14 (sparseMul 3 (sparseMul 2 jetB))) = baseB := by
  decide +kernel

/-- The `T₁₃`-relation `b_{13n} + [13 ∣ n]·13·b_{n/13} = 6 bₙ` for `b = a - a'`, through the
Sturm bound `16`. -/
def HeckeListT13 (a a' : List ℤ) : Prop :=
  ∀ n : Fin 17, (a.getD (13 * n) 0 - a'.getD (13 * n) 0) +
      (if 13 ∣ (n : ℕ) then 13 * (a.getD (n / 13) 0 - a'.getD (n / 13) 0) else 0) =
    6 * (a.getD n 0 - a'.getD n 0)

instance (a a' : List ℤ) : Decidable (HeckeListT13 a a') := by
  unfold HeckeListT13; infer_instance

theorem hecke13_jet42 : HeckeListT13 jetA jetB := by decide +kernel

theorem jet42_one : jetA.getD 1 0 - jetB.getD 1 0 = 1 := by decide +kernel

theorem jet42_thirteen : jetA.getD 13 0 - jetB.getD 13 0 = 6 := by decide +kernel

/-! ### Divisors of 42 and the exponent vectors -/

theorem divisors42 : (42 : ℕ).divisors = {1, 2, 3, 6, 7, 14, 21, 42} := by decide

theorem sum_div42 {β : Type*} [AddCommMonoid β] (g : ℕ → β) :
    ∑ δ ∈ (42 : ℕ).divisors, g δ =
      g 1 + (g 2 + (g 3 + (g 6 + (g 7 + (g 14 + (g 21 + g 42)))))) := by
  rw [divisors42]
  simp

theorem prod_div42 {β : Type*} [CommMonoid β] (g : ℕ → β) :
    ∏ δ ∈ (42 : ℕ).divisors, g δ =
      g 1 * (g 2 * (g 3 * (g 6 * (g 7 * (g 14 * (g 21 * g 42)))))) := by
  rw [divisors42]
  simp

/-- `η(2τ)²η(3τ)²η(14τ)²η(21τ)² / (η(τ)η(6τ)η(7τ)η(42τ))`. -/
def rA (δ : ℕ) : ℤ := if δ = 1 ∨ δ = 6 ∨ δ = 7 ∨ δ = 42 then -1 else 2

/-- `η(τ)²η(6τ)²η(7τ)²η(42τ)² / (η(2τ)η(3τ)η(14τ)η(21τ))`. -/
def rB (δ : ℕ) : ℤ := if δ = 2 ∨ δ = 3 ∨ δ = 14 ∨ δ = 21 then -1 else 2

theorem hkA : ∑ δ ∈ (42 : ℕ).divisors, rA δ = 2 * (2 : ℤ) := by
  rw [sum_div42]; simp [rA]

theorem hkB : ∑ δ ∈ (42 : ℕ).divisors, rB δ = 2 * (2 : ℤ) := by
  rw [sum_div42]; simp [rB]

theorem heA : ∑ δ ∈ (42 : ℕ).divisors, (δ : ℤ) * rA δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_div42]; simp [rA]

theorem heB : ∑ δ ∈ (42 : ℕ).divisors, (δ : ℤ) * rB δ = 24 * ((3 : ℕ) : ℤ) := by
  rw [sum_div42]; simp [rB]

theorem h24A : (24 : ℤ) ∣ ∑ δ ∈ (42 : ℕ).divisors, (δ : ℤ) * rA δ := by
  rw [heA]; exact dvd_mul_right _ _

theorem h24B : (24 : ℤ) ∣ ∑ δ ∈ (42 : ℕ).divisors, (δ : ℤ) * rB δ := by
  rw [heB]; exact dvd_mul_right _ _

theorem h24'A : (24 : ℤ) ∣ ∑ δ ∈ (42 : ℕ).divisors, ((42 / δ : ℕ) : ℤ) * rA δ := by
  rw [sum_div42]; simp [rA]

theorem h24'B : (24 : ℤ) ∣ ∑ δ ∈ (42 : ℕ).divisors, ((42 / δ : ℕ) : ℤ) * rB δ := by
  rw [sum_div42]; simp [rB]

/-! ### Character and cusps -/

theorem coprime_of_mem42 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 42) : IsCoprime (42 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (42 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

theorem kron_sq42 {a d : ℤ} (ha : a ∣ 42) (hd : IsCoprime (42 : ℤ) d) :
    (kroneckerSym a d : ℂ) ^ 2 = 1 :=
  sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left ha))

theorem kron_mul42 {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (d : ℤ) :
    (kroneckerSym (a * a') d : ℂ) = kroneckerSym a d * kroneckerSym a' d := by
  rw [kroneckerSym_mul_left ha ha', Int.cast_mul]

theorem kron_neg_one_sq42 (d : ℤ) : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
  rw [zpow_two, ← sq]
  exact sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)

/-- The values `(δ/d)` for `δ ∣ 42`, in terms of `(2/d)`, `(3/d)`, `(7/d)`. -/
theorem kron42_values {d : ℤ} (hd : IsCoprime (42 : ℤ) d) :
    (kroneckerSym 1 d : ℂ) = 1 ∧
    (kroneckerSym 6 d : ℂ) = kroneckerSym 2 d * kroneckerSym 3 d ∧
    (kroneckerSym 14 d : ℂ) = kroneckerSym 2 d * kroneckerSym 7 d ∧
    (kroneckerSym 21 d : ℂ) = kroneckerSym 3 d * kroneckerSym 7 d ∧
    (kroneckerSym 42 d : ℂ) = kroneckerSym 2 d * (kroneckerSym 3 d * kroneckerSym 7 d) := by
  have h1 : (kroneckerSym 1 d : ℂ) = 1 := by
    have := kron_sq42 (a := 1) (by norm_num) hd
    have h1' : (kroneckerSym 1 d : ℂ) = (kroneckerSym (1 * 1) d : ℂ) := by norm_num
    rw [kron_mul42 (by norm_num) (by norm_num), ← sq, this] at h1'
    exact h1'
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [← kron_mul42 (by norm_num) (by norm_num)]; norm_num
  · rw [← kron_mul42 (by norm_num) (by norm_num)]; norm_num
  · rw [← kron_mul42 (by norm_num) (by norm_num)]; norm_num
  · rw [← kron_mul42 (by norm_num) (by norm_num), ← kron_mul42 (by norm_num) (by norm_num)]
    norm_num

/-- `x² = 1` gives `x = ±1`. -/
theorem eq_one_or_neg_one_of_sq {x : ℂ} (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 :=
  mul_self_eq_one_iff.mp (by rw [← sq]; exact hx)

/-- The character of `EA` is trivial on `Γ₀(42)`. -/
theorem scalar_oneA {d : ℤ} (hd : IsCoprime (42 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (42 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rA δ = 1 := by
  obtain ⟨h1, h6, h14, h21, h42⟩ := kron42_values hd
  have h2 := kron_sq42 (a := 2) (by norm_num) hd
  have h3 := kron_sq42 (a := 3) (by norm_num) hd
  have h7 := kron_sq42 (a := 7) (by norm_num) hd
  rw [kron_neg_one_sq42, one_mul, prod_div42]
  simp only [rA]
  norm_num
  rw [h6, h14, h21, h42]
  rcases eq_one_or_neg_one_of_sq h2 with e2 | e2 <;>
  rcases eq_one_or_neg_one_of_sq h3 with e3 | e3 <;>
  rcases eq_one_or_neg_one_of_sq h7 with e7 | e7 <;>
  · rw [e2, e3, e7]; norm_num

/-- The character of `EB` is trivial on `Γ₀(42)`. -/
theorem scalar_oneB {d : ℤ} (hd : IsCoprime (42 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (42 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rB δ = 1 := by
  obtain ⟨h1, h6, h14, h21, h42⟩ := kron42_values hd
  have h2 := kron_sq42 (a := 2) (by norm_num) hd
  have h3 := kron_sq42 (a := 3) (by norm_num) hd
  have h7 := kron_sq42 (a := 7) (by norm_num) hd
  rw [kron_neg_one_sq42, one_mul, prod_div42]
  simp only [rB]
  norm_num
  rw [h6, h14, h21, h42]
  rcases eq_one_or_neg_one_of_sq h2 with e2 | e2 <;>
  rcases eq_one_or_neg_one_of_sq h3 with e3 | e3 <;>
  rcases eq_one_or_neg_one_of_sq h7 with e7 | e7 <;>
  · rw [e2, e3, e7]; norm_num

/-- Positivity of the order at every cusp, reduced to the eight divisors of `42`. -/
theorem order_pos_of_divisors {r : ℕ → ℤ}
    (h : ∀ g ∈ (42 : ℕ).divisors, 0 < etaQuotientOrder 42 r g) (c : ℤ) :
    0 < etaQuotientOrder 42 r c :=
  (forall_etaQuotientOrder_iff 42 r (p := fun x ↦ 0 < x)).mpr h c

theorem order_posA (c : ℤ) : 0 < etaQuotientOrder 42 rA c := by
  refine order_pos_of_divisors (fun g hg ↦ ?_) c
  rw [divisors42] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [etaQuotientOrder_def, sum_div42]; simp [rA]; norm_num)

theorem order_posB (c : ℤ) : 0 < etaQuotientOrder 42 rB c := by
  refine order_pos_of_divisors (fun g hg ↦ ?_) c
  rw [divisors42] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [etaQuotientOrder_def, sum_div42]; simp [rB]; norm_num)

/-! ### The cusp forms -/

/-- **`EA = η(2τ)²η(3τ)²η(14τ)²η(21τ)² / (η(τ)η(6τ)η(7τ)η(42τ)) ∈ S₂(Γ₀(42))`**. -/
noncomputable def EA : SH (Gamma0 42) where
  toFun := fun τ : ℍ ↦ etaQuotient 42 rA τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkA h24A h24'A hγ, scalar_oneA (coprime_of_mem42 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 42 rA
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 42 rA hkA γ).mpr (order_posA _)

/-- **`EB = η(τ)²η(6τ)²η(7τ)²η(42τ)² / (η(2τ)η(3τ)η(14τ)η(21τ)) ∈ S₂(Γ₀(42))`**. -/
noncomputable def EB : SH (Gamma0 42) where
  toFun := fun τ : ℍ ↦ etaQuotient 42 rB τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkB h24B h24'B hγ, scalar_oneB (coprime_of_mem42 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 42 rB
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 42 rB hkB γ).mpr (order_posB _)

theorem coe_EA : ⇑EA = fun τ : ℍ ↦ etaQuotient 42 rA τ := rfl
theorem coe_EB : ⇑EB = fun τ : ℍ ↦ etaQuotient 42 rB τ := rfl

/-! ### `q`-expansions through `q²⁰⁹` -/

theorem represents_baseA : represents baseA
    (expand 2 (by norm_num) (pentagonalSeries ℤ) * (expand 2 (by norm_num) (pentagonalSeries ℤ) *
    (expand 3 (by norm_num) (pentagonalSeries ℤ) * (expand 3 (by norm_num) (pentagonalSeries ℤ) *
    (expand 14 (by norm_num) (pentagonalSeries ℤ) * (expand 14 (by norm_num) (pentagonalSeries ℤ) *
    (expand 21 (by norm_num) (pentagonalSeries ℤ) * (expand 21 (by norm_num) (pentagonalSeries ℤ) *
    X ^ 1)))))))) :=
  represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_mono 1) 21 _) 21 _) 14 _) 14 _) 3 _) 3 _) 2 _) 2 _

theorem represents_baseB : represents baseB
    (expand 1 (by norm_num) (pentagonalSeries ℤ) * (expand 1 (by norm_num) (pentagonalSeries ℤ) *
    (expand 6 (by norm_num) (pentagonalSeries ℤ) * (expand 6 (by norm_num) (pentagonalSeries ℤ) *
    (expand 7 (by norm_num) (pentagonalSeries ℤ) * (expand 7 (by norm_num) (pentagonalSeries ℤ) *
    (expand 42 (by norm_num) (pentagonalSeries ℤ) * (expand 42 (by norm_num) (pentagonalSeries ℤ) *
    X ^ 3)))))))) :=
  represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_mono 3) 42 _) 42 _) 7 _) 7 _) 6 _) 6 _) 1 _) 1 _

/-- `jetA` is the integral Euler series of `EA` through `q²⁰⁹`. -/
theorem represents_jetA : represents jetA (Paper60.etaEulerSeries 42 rA 1) := by
  have h1 := represents_sparseDiv (d := 42) (by norm_num) represents_baseA checkA
  have h2 := represents_sparseDiv (d := 7) (by norm_num) (b := sparseMul 6 (sparseMul 1 jetA))
    h1 rfl
  have h3 := represents_sparseDiv (d := 6) (by norm_num) (b := sparseMul 1 jetA) h2 rfl
  have h4 := represents_sparseDiv (d := 1) (by norm_num) (b := jetA) h3 rfl
  convert h4 using 1
  rw [Paper60.etaEulerSeries, prod_div42]
  simp [Paper60.etaEulerFactor, rA]
  ring

/-- `jetB` is the integral Euler series of `EB` through `q²⁰⁹`. -/
theorem represents_jetB : represents jetB (Paper60.etaEulerSeries 42 rB 3) := by
  have h1 := represents_sparseDiv (d := 21) (by norm_num) represents_baseB checkB
  have h2 := represents_sparseDiv (d := 14) (by norm_num) (b := sparseMul 3 (sparseMul 2 jetB))
    h1 rfl
  have h3 := represents_sparseDiv (d := 3) (by norm_num) (b := sparseMul 2 jetB) h2 rfl
  have h4 := represents_sparseDiv (d := 2) (by norm_num) (b := jetB) h3 rfl
  convert h4 using 1
  rw [Paper60.etaEulerSeries, prod_div42]
  simp [Paper60.etaEulerFactor, rB]
  ring

theorem coeff_EA {n : ℕ} (hn : n < 210) :
    (qExpansion 1 (EA : ℍ → ℂ)).coeff n = (jetA.getD n 0 : ℂ) := by
  rw [coe_EA, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 42 rA 1 heA, coeff_map,
    ← represents_jetA n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_EB {n : ℕ} (hn : n < 210) :
    (qExpansion 1 (EB : ℍ → ℂ)).coeff n = (jetB.getD n 0 : ℂ) := by
  rw [coe_EB, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 42 rB 3 heB, coeff_map,
    ← represents_jetB n (by rw [L_eq]; exact hn)]
  simp

/-- **The level-42 form `F42 = EA - EB`.** -/
noncomputable def F42 : SH (Gamma0 42) := EA - EB

/-- **Coefficients of `F42`** through `q²⁰⁹`. -/
theorem coeff_F42 {n : ℕ} (hn : n < 210) :
    (qExpansion 1 (F42 : ℍ → ℂ)).coeff n = ((jetA.getD n 0 - jetB.getD n 0 : ℤ) : ℂ) := by
  rw [← coeffLin_apply, F42, map_sub, coeffLin_apply, coeffLin_apply, coeff_EA hn, coeff_EB hn]
  push_cast
  rfl

theorem coeff_one_F42 : (qExpansion 1 (F42 : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_F42 (by norm_num), jet42_one]
  simp

theorem coeff_thirteen_F42 : (qExpansion 1 (F42 : ℍ → ℂ)).coeff 13 = 6 := by
  rw [coeff_F42 (by norm_num), jet42_thirteen]
  simp

theorem F42_ne_zero : F42 ≠ 0 := by
  intro h
  have h1 := coeff_one_F42
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

/-! ### Sturm bound and the eigen-relation -/

theorem index_G42 : Nat.card (𝒮ℒ ⧸ ((Gamma0 42).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 96 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (42 : ℕ) = 2 * (3 * 7) by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), Gamma0_index_mul_of_coprime (by norm_num),
    Gamma0_prime_index 2 (by norm_num), Gamma0_prime_index 3 (by norm_num),
    Gamma0_prime_index 7 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(42))`: coefficients `0, …, 16` determine a form. -/
theorem eq_of_coeff42 (f g : SH (Gamma0 42))
    (h : ∀ n ≤ 16, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G42] at hi
  have hi' : i ≤ 16 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₁₃ F42 = 6 F42`** on the actual `S₂(Γ₀(42))`. -/
theorem T13_F42 : heckeGamma0 42 13 F42 = (6 : ℂ) • F42 := by
  apply eq_of_coeff42
  intro n hn
  rw [← coeffLin_apply 42 n ((6 : ℂ) • F42), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_F42 (n := 13 * n) (by omega),
    coeff_F42 (n := n) (by omega), coeff_F42 (n := n / 13) (by omega)]
  have hk := hecke13_jet42 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h13
  · simp only [h13, ite_true] at hk
    exact_mod_cast hk
  · simp only [h13, ite_false] at hk
    exact_mod_cast hk

/-- Real-eigenvalue form, for `Hecke720.trace_sq_ge_of_eigen`. -/
theorem T13_F42_real : heckeGamma0 42 13 F42 = (((6 : ℝ)) : ℂ) • F42 := by
  rw [T13_F42]; norm_num

/-- Integer-eigenvalue form, for `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`. -/
theorem T13_F42_int : heckeGamma0 42 13 F42 = (((6 : ℤ)) : ℂ) • F42 := by
  rw [T13_F42]; norm_num

end Paper60.CharacterHeckeWork.Hecke504
