import Paper60.CharacterHeckeWork.Hecke504.Jet210

/-! # Stage Hecke567: a `T₂`-stable plane in `S₂(Γ₀(81))` with `T₂² = 3`

* `EA = η(9τ)⁶ / (η(3τ)η(27τ))` and `EC = η(3τ)η(9τ)²η(27τ)` are **actual** elements of
  `S₂(Γ₀(81)) = SH (Gamma0 81)`:
  * weight `2` (`Σ r = 4`);
  * Ligozat: `Σ δ r_δ = 24` resp. `48`, `Σ (81/δ) r_δ = 24` resp. `48`;
  * trivial character: the Kronecker scalar is `(3/d)⁻¹(9/d)⁶(27/d)⁻¹ = 1` resp.
    `(3/d)(9/d)²(27/d) = 1`, since `(9/d) = (3/d)²` and `(27/d) = (3/d)³`;
  * positive order at every cusp (checked at the five divisors of `81`).
* `EA = q + q⁴ + 2q⁷ - 3q¹⁰ - …`, `EC = q² - q⁵ - q⁸ - 2q¹¹ + …`.
  The jet of `EA` through `q²⁰⁹` is a literal list certified by one kernel check
  (`checkA`: multiplying back by `∏(1-q³ⁿ)(1-q²⁷ⁿ)` gives the numerator jet). The jet of `EC` is
  computed directly by `sparseMul`.
* `T2_EA : T₂ EA = 3 EC` and `T2_EC : T₂ EC = EA` on `S₂(Γ₀(81))`, from the Sturm bound
  (`[SL₂(ℤ):Γ₀(81)] = 108`, bound `18`), Hecke510's `coeff_hecke` (`2 ∤ 81`) and kernel list
  checks through `q³⁶`.
* Hence `fPlus = EA + √3·EC` and `fMinus = EA - √3·EC` are nonzero (`a₁ = 1`) `T₂`-eigenforms with
  eigenvalues `√3` and `-√3` (`T2_fPlus`, `T2_fMinus`).

The search that found `EA`, `EC` (`Scratch.lean`, unverified `#eval`) is a guide only. -/

namespace Paper60.CharacterHeckeWork.Hecke567

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open Paper60.CharacterHeckeWork.Hecke504 (Jet sparseMul mono represents represents_sparseMul
  represents_sparseDiv represents_mono L_eq)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ### Kernel data -/

/-- Numerator jet of `EA`: `q ∏ (1-q⁹ⁿ)⁶` through `q²⁰⁹`. -/
def baseA : Jet := sparseMul 9 (sparseMul 9 (sparseMul 9 (sparseMul 9 (sparseMul 9
  (sparseMul 9 (mono 1))))))

/-- The jet of `EA` through `q²⁰⁹` (literal; certified by `checkA`). -/
def jetA : Jet := [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, -3, 0, 0, -1, 0, 0, -5, 0, 0, 2, 0, 0, -6, 0, 0,
  -2, 0, 0, 2, 0, 0, 8, 0, 0, 9, 0, 0, -7, 0, 0, 3, 0, 0, 2, 0, 0, 6, 0, 0, -3, 0, 0, -1, 0, 0, 6,
  0, 0, 3, 0, 0, -7, 0, 0, 1, 0, 0, -10, 0, 0, -6, 0, 0, -7, 0, 0, 2, 0, 0, 2, 0, 0, -12, 0, 0, -9,
  0, 0, 6, 0, 0, -2, 0, 0, 12, 0, 0, 2, 0, 0, -2, 0, 0, 8, 0, 0, 0, 0, 0, 11, 0, 0, -10, 0, 0, -6,
  0, 0, 24, 0, 0, 1, 0, 0, 8, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, -9, 0, 0, 8, 0, 0, -18, 0, 0, -3, 0,
  0, -7, 0, 0, 20, 0, 0, -12, 0, 0, 17, 0, 0, 9, 0, 0, -16, 0, 0, -24, 0, 0, -12, 0, 0, 2, 0, 0, -4,
  0, 0, -9, 0, 0, 2, 0, 0, -6, 0, 0, -18, 0, 0, -6, 0, 0, -1, 0, 0, -3, 0, 0, 20, 0, 0, 12, 0, 0,
  12, 0, 0, 5, 0]

/-- The jet of `EC = q² ∏ (1-q³ⁿ)(1-q⁹ⁿ)²(1-q²⁷ⁿ)` through `q²⁰⁹` (computable). -/
def jetC : Jet := sparseMul 3 (sparseMul 9 (sparseMul 9 (sparseMul 27 (mono 2))))

set_option maxRecDepth 100000 in
/-- **Certificate for `jetA`**: multiplying it by `∏(1-q³ⁿ)(1-q²⁷ⁿ)` gives `baseA`. -/
theorem checkA : sparseMul 27 (sparseMul 3 jetA) = baseA := by
  decide +kernel

/-- `T₂ EA = 3 EC` on coefficients: `a_{2n} + [2 ∣ n]·2·a_{n/2} = 3 cₙ` for `n ≤ 18`. -/
def HeckeT2AC (a c : List ℤ) : Prop :=
  ∀ n : Fin 19, a.getD (2 * n) 0 + (if 2 ∣ (n : ℕ) then 2 * a.getD (n / 2) 0 else 0) =
    3 * c.getD n 0

/-- `T₂ EC = EA` on coefficients: `c_{2n} + [2 ∣ n]·2·c_{n/2} = aₙ` for `n ≤ 18`. -/
def HeckeT2CA (a c : List ℤ) : Prop :=
  ∀ n : Fin 19, c.getD (2 * n) 0 + (if 2 ∣ (n : ℕ) then 2 * c.getD (n / 2) 0 else 0) =
    a.getD n 0

instance (a c : List ℤ) : Decidable (HeckeT2AC a c) := by unfold HeckeT2AC; infer_instance
instance (a c : List ℤ) : Decidable (HeckeT2CA a c) := by unfold HeckeT2CA; infer_instance

theorem hecke2_AC : HeckeT2AC jetA jetC := by decide +kernel

theorem hecke2_CA : HeckeT2CA jetA jetC := by decide +kernel

theorem jetA_one : jetA.getD 1 0 = 1 := by decide +kernel

theorem jetC_one : jetC.getD 1 0 = 0 := by decide +kernel

theorem jetC_two : jetC.getD 2 0 = 1 := by decide +kernel

/-! ### Divisors of 81 and the exponent vectors -/

theorem divisors81 : (81 : ℕ).divisors = {1, 3, 9, 27, 81} := by decide

theorem sum_div81 {β : Type*} [AddCommMonoid β] (g : ℕ → β) :
    ∑ δ ∈ (81 : ℕ).divisors, g δ = g 1 + (g 3 + (g 9 + (g 27 + g 81))) := by
  rw [divisors81]
  simp

theorem prod_div81 {β : Type*} [CommMonoid β] (g : ℕ → β) :
    ∏ δ ∈ (81 : ℕ).divisors, g δ = g 1 * (g 3 * (g 9 * (g 27 * g 81))) := by
  rw [divisors81]
  simp

/-- `η(9τ)⁶ / (η(3τ)η(27τ))`. -/
def rA (δ : ℕ) : ℤ := if δ = 3 then -1 else if δ = 9 then 6 else if δ = 27 then -1 else 0

/-- `η(3τ)η(9τ)²η(27τ)`. -/
def rC (δ : ℕ) : ℤ := if δ = 3 then 1 else if δ = 9 then 2 else if δ = 27 then 1 else 0

theorem hkA : ∑ δ ∈ (81 : ℕ).divisors, rA δ = 2 * (2 : ℤ) := by
  rw [sum_div81]; simp [rA]

theorem hkC : ∑ δ ∈ (81 : ℕ).divisors, rC δ = 2 * (2 : ℤ) := by
  rw [sum_div81]; simp [rC]

theorem heA : ∑ δ ∈ (81 : ℕ).divisors, (δ : ℤ) * rA δ = 24 * ((1 : ℕ) : ℤ) := by
  rw [sum_div81]; simp [rA]

theorem heC : ∑ δ ∈ (81 : ℕ).divisors, (δ : ℤ) * rC δ = 24 * ((2 : ℕ) : ℤ) := by
  rw [sum_div81]; simp [rC]

theorem h24A : (24 : ℤ) ∣ ∑ δ ∈ (81 : ℕ).divisors, (δ : ℤ) * rA δ := by
  rw [heA]; exact dvd_mul_right _ _

theorem h24C : (24 : ℤ) ∣ ∑ δ ∈ (81 : ℕ).divisors, (δ : ℤ) * rC δ := by
  rw [heC]; exact dvd_mul_right _ _

theorem h24'A : (24 : ℤ) ∣ ∑ δ ∈ (81 : ℕ).divisors, ((81 / δ : ℕ) : ℤ) * rA δ := by
  rw [sum_div81]; simp [rA]

theorem h24'C : (24 : ℤ) ∣ ∑ δ ∈ (81 : ℕ).divisors, ((81 / δ : ℕ) : ℤ) * rC δ := by
  rw [sum_div81]; simp [rC]

/-! ### Character and cusps -/

theorem coprime_of_mem81 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 81) : IsCoprime (81 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (81 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

theorem kron_sq81 {a d : ℤ} (ha : a ∣ 81) (hd : IsCoprime (81 : ℤ) d) :
    (kroneckerSym a d : ℂ) ^ 2 = 1 :=
  sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left ha))

theorem kron_mul81 {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (d : ℤ) :
    (kroneckerSym (a * a') d : ℂ) = kroneckerSym a d * kroneckerSym a' d := by
  rw [kroneckerSym_mul_left ha ha', Int.cast_mul]

theorem kron_neg_one_sq81 (d : ℤ) : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
  rw [zpow_two, ← sq]
  exact sq_intCast_kroneckerSym_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)

/-- The values `(δ/d)` for `δ ∣ 81`, in terms of `(3/d)`. -/
theorem kron81_values {d : ℤ} (hd : IsCoprime (81 : ℤ) d) :
    (kroneckerSym 1 d : ℂ) = 1 ∧
    (kroneckerSym 9 d : ℂ) = kroneckerSym 3 d * kroneckerSym 3 d ∧
    (kroneckerSym 27 d : ℂ) = kroneckerSym 3 d * (kroneckerSym 3 d * kroneckerSym 3 d) ∧
    (kroneckerSym 81 d : ℂ) =
      (kroneckerSym 3 d * kroneckerSym 3 d) * (kroneckerSym 3 d * kroneckerSym 3 d) := by
  have h1 : (kroneckerSym 1 d : ℂ) = 1 := by
    have := kron_sq81 (a := 1) (by norm_num) hd
    have h1' : (kroneckerSym 1 d : ℂ) = (kroneckerSym (1 * 1) d : ℂ) := by norm_num
    rw [kron_mul81 (by norm_num) (by norm_num), ← sq, this] at h1'
    exact h1'
  have h9 : (kroneckerSym 9 d : ℂ) = kroneckerSym 3 d * kroneckerSym 3 d := by
    rw [← kron_mul81 (by norm_num) (by norm_num)]; norm_num
  have h27 : (kroneckerSym 27 d : ℂ) = kroneckerSym 3 d * (kroneckerSym 3 d * kroneckerSym 3 d) := by
    rw [← h9, ← kron_mul81 (by norm_num) (by norm_num)]; norm_num
  refine ⟨h1, h9, h27, ?_⟩
  rw [← h9, ← kron_mul81 (by norm_num) (by norm_num)]; norm_num

/-- `x² = 1` gives `x = ±1`. -/
theorem eq_one_or_neg_one_of_sq81 {x : ℂ} (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 :=
  mul_self_eq_one_iff.mp (by rw [← sq]; exact hx)

/-- The character of `EA` is trivial on `Γ₀(81)`. -/
theorem scalar_oneA {d : ℤ} (hd : IsCoprime (81 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (81 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rA δ = 1 := by
  obtain ⟨h1, h9, h27, h81⟩ := kron81_values hd
  have h3 := kron_sq81 (a := 3) (by norm_num) hd
  rw [kron_neg_one_sq81, one_mul, prod_div81]
  simp only [rA]
  norm_num
  rw [h9, h27]
  rcases eq_one_or_neg_one_of_sq81 h3 with e3 | e3 <;>
  · rw [e3]; norm_num

/-- The character of `EC` is trivial on `Γ₀(81)`. -/
theorem scalar_oneC {d : ℤ} (hd : IsCoprime (81 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (81 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rC δ = 1 := by
  obtain ⟨h1, h9, h27, h81⟩ := kron81_values hd
  have h3 := kron_sq81 (a := 3) (by norm_num) hd
  rw [kron_neg_one_sq81, one_mul, prod_div81]
  simp only [rC]
  norm_num
  rw [h9, h27]
  rcases eq_one_or_neg_one_of_sq81 h3 with e3 | e3 <;>
  · rw [e3]; norm_num

/-- Positivity of the order at every cusp, reduced to the five divisors of `81`. -/
theorem order_pos_of_divisors81 {r : ℕ → ℤ}
    (h : ∀ g ∈ (81 : ℕ).divisors, 0 < etaQuotientOrder 81 r g) (c : ℤ) :
    0 < etaQuotientOrder 81 r c :=
  (forall_etaQuotientOrder_iff 81 r (p := fun x ↦ 0 < x)).mpr h c

theorem order_posA (c : ℤ) : 0 < etaQuotientOrder 81 rA c := by
  refine order_pos_of_divisors81 (fun g hg ↦ ?_) c
  rw [divisors81] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    (rw [etaQuotientOrder_def, sum_div81]; simp [rA]; norm_num)

theorem order_posC (c : ℤ) : 0 < etaQuotientOrder 81 rC c := by
  refine order_pos_of_divisors81 (fun g hg ↦ ?_) c
  rw [divisors81] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    (rw [etaQuotientOrder_def, sum_div81]; simp [rC]; norm_num)

/-! ### The cusp forms -/

/-- **`EA = η(9τ)⁶ / (η(3τ)η(27τ)) ∈ S₂(Γ₀(81))`**. -/
noncomputable def EA : SH (Gamma0 81) where
  toFun := fun τ : ℍ ↦ etaQuotient 81 rA τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkA h24A h24'A hγ, scalar_oneA (coprime_of_mem81 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 81 rA
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 81 rA hkA γ).mpr (order_posA _)

/-- **`EC = η(3τ)η(9τ)²η(27τ) ∈ S₂(Γ₀(81))`**. -/
noncomputable def EC : SH (Gamma0 81) where
  toFun := fun τ : ℍ ↦ etaQuotient 81 rC τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      etaQuotient_slash_eq_smul hkC h24C h24'C hγ, scalar_oneC (coprime_of_mem81 hγ), one_smul]
  holo' := mdifferentiable_etaQuotient 81 rC
  zero_at_cusps' hcusp := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    exact (isZeroAtImInfty_etaQuotient_slash_iff 81 rC hkC γ).mpr (order_posC _)

theorem coe_EA : ⇑EA = fun τ : ℍ ↦ etaQuotient 81 rA τ := rfl
theorem coe_EC : ⇑EC = fun τ : ℍ ↦ etaQuotient 81 rC τ := rfl

/-! ### `q`-expansions through `q²⁰⁹` -/

theorem represents_baseA : represents baseA
    (expand 9 (by norm_num) (pentagonalSeries ℤ) * (expand 9 (by norm_num) (pentagonalSeries ℤ) *
    (expand 9 (by norm_num) (pentagonalSeries ℤ) * (expand 9 (by norm_num) (pentagonalSeries ℤ) *
    (expand 9 (by norm_num) (pentagonalSeries ℤ) * (expand 9 (by norm_num) (pentagonalSeries ℤ) *
    X ^ 1)))))) :=
  represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_sparseMul (represents_mono 1) 9 _) 9 _) 9 _) 9 _) 9 _) 9 _

theorem represents_jetC : represents jetC
    (expand 3 (by norm_num) (pentagonalSeries ℤ) * (expand 9 (by norm_num) (pentagonalSeries ℤ) *
    (expand 9 (by norm_num) (pentagonalSeries ℤ) * (expand 27 (by norm_num) (pentagonalSeries ℤ) *
    X ^ 2)))) :=
  represents_sparseMul (represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_mono 2) 27 _) 9 _) 9 _) 3 _

/-- `jetA` is the integral Euler series of `EA` through `q²⁰⁹`. -/
theorem represents_jetA : represents jetA (Paper60.etaEulerSeries 81 rA 1) := by
  have h1 := represents_sparseDiv (d := 27) (by norm_num) represents_baseA checkA
  have h2 := represents_sparseDiv (d := 3) (by norm_num) (b := jetA) h1 rfl
  convert h2 using 1
  rw [Paper60.etaEulerSeries, prod_div81]
  simp [Paper60.etaEulerFactor, rA]
  ring

/-- `jetC` is the integral Euler series of `EC` through `q²⁰⁹`. -/
theorem represents_jetC' : represents jetC (Paper60.etaEulerSeries 81 rC 2) := by
  convert represents_jetC using 1
  rw [Paper60.etaEulerSeries, prod_div81]
  simp [Paper60.etaEulerFactor, rC]
  ring

theorem coeff_EA {n : ℕ} (hn : n < 210) :
    (qExpansion 1 (EA : ℍ → ℂ)).coeff n = (jetA.getD n 0 : ℂ) := by
  rw [coe_EA, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 81 rA 1 heA, coeff_map,
    ← represents_jetA n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_EC {n : ℕ} (hn : n < 210) :
    (qExpansion 1 (EC : ℍ → ℂ)).coeff n = (jetC.getD n 0 : ℂ) := by
  rw [coe_EC, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 81 rC 2 heC, coeff_map,
    ← represents_jetC' n (by rw [L_eq]; exact hn)]
  simp

theorem coeff_one_EA : (qExpansion 1 (EA : ℍ → ℂ)).coeff 1 = 1 := by
  rw [coeff_EA (by norm_num), jetA_one]
  simp

theorem coeff_one_EC : (qExpansion 1 (EC : ℍ → ℂ)).coeff 1 = 0 := by
  rw [coeff_EC (by norm_num), jetC_one]
  simp

theorem coeff_two_EC : (qExpansion 1 (EC : ℍ → ℂ)).coeff 2 = 1 := by
  rw [coeff_EC (by norm_num), jetC_two]
  simp

/-! ### Sturm bound and the `T₂`-relations -/

theorem index_G81 : Nat.card (𝒮ℒ ⧸ ((Gamma0 81).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 108 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (81 : ℕ) = 3 ^ 4 by norm_num,
    Gamma0_prime_power_index 3 (by norm_num) 4 (by norm_num)]
  norm_num

/-- Sturm bound on `S₂(Γ₀(81))`: coefficients `0, …, 18` determine a form. -/
theorem eq_of_coeff81 (f g : SH (Gamma0 81))
    (h : ∀ n ≤ 18, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G81] at hi
  have hi' : i ≤ 18 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **`T₂ EA = 3 EC`** on the actual `S₂(Γ₀(81))`. -/
theorem T2_EA : heckeGamma0 81 2 EA = (3 : ℂ) • EC := by
  apply eq_of_coeff81
  intro n hn
  rw [← coeffLin_apply 81 n ((3 : ℂ) • EC), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_EA (n := 2 * n) (by omega),
    coeff_EC (n := n) (by omega), coeff_EA (n := n / 2) (by omega)]
  have hk := hecke2_AC ⟨n, by omega⟩
  simp only at hk
  split_ifs with h2
  · simp only [h2, ite_true] at hk
    exact_mod_cast hk
  · simp only [h2, ite_false] at hk
    exact_mod_cast hk

/-- **`T₂ EC = EA`** on the actual `S₂(Γ₀(81))`. -/
theorem T2_EC : heckeGamma0 81 2 EC = EA := by
  apply eq_of_coeff81
  intro n hn
  rw [coeff_hecke (by norm_num) (by norm_num), coeff_EC (n := 2 * n) (by omega),
    coeff_EA (n := n) (by omega), coeff_EC (n := n / 2) (by omega)]
  have hk := hecke2_CA ⟨n, by omega⟩
  simp only at hk
  split_ifs with h2
  · simp only [h2, ite_true] at hk
    exact_mod_cast hk
  · simp only [h2, ite_false] at hk
    exact_mod_cast hk

/-- `T₂² EA = 3 EA`: the plane `⟨EA, EC⟩` is `T₂`-stable with `T₂² = 3`. -/
theorem T2_sq_EA : heckeGamma0 81 2 (heckeGamma0 81 2 EA) = (3 : ℂ) • EA := by
  rw [T2_EA, map_smul, T2_EC]

theorem T2_sq_EC : heckeGamma0 81 2 (heckeGamma0 81 2 EC) = (3 : ℂ) • EC := by
  rw [T2_EC, T2_EA]

/-! ### The two eigenforms `EA ± √3·EC` -/

/-- `√3` as a complex number. -/
noncomputable abbrev s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem s3_mul_s3 : s3 * s3 = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `fPlus = EA + √3·EC`. -/
noncomputable def fPlus : SH (Gamma0 81) := EA + s3 • EC

/-- `fMinus = EA - √3·EC`. -/
noncomputable def fMinus : SH (Gamma0 81) := EA - s3 • EC

/-- **`T₂ fPlus = √3 · fPlus`**. -/
theorem T2_fPlus : heckeGamma0 81 2 fPlus = ((Real.sqrt 3 : ℝ) : ℂ) • fPlus := by
  rw [fPlus, map_add, map_smul, T2_EA, T2_EC, smul_add, smul_smul, s3_mul_s3, add_comm]

/-- **`T₂ fMinus = -√3 · fMinus`**. -/
theorem T2_fMinus : heckeGamma0 81 2 fMinus = ((-Real.sqrt 3 : ℝ) : ℂ) • fMinus := by
  rw [fMinus, map_sub, map_smul, T2_EA, T2_EC, Complex.ofReal_neg, smul_sub, smul_smul,
    neg_mul, s3_mul_s3]
  module

theorem coeff_one_fPlus : (qExpansion 1 (fPlus : ℍ → ℂ)).coeff 1 = 1 := by
  rw [← coeffLin_apply, fPlus, map_add, map_smul, coeffLin_apply, coeffLin_apply, coeff_one_EA,
    coeff_one_EC]
  simp

theorem coeff_one_fMinus : (qExpansion 1 (fMinus : ℍ → ℂ)).coeff 1 = 1 := by
  rw [← coeffLin_apply, fMinus, map_sub, map_smul, coeffLin_apply, coeffLin_apply, coeff_one_EA,
    coeff_one_EC]
  simp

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

theorem EA_ne_zero : EA ≠ 0 := by
  intro h
  have h1 := coeff_one_EA
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

theorem EC_ne_zero : EC ≠ 0 := by
  intro h
  have h1 := coeff_two_EC
  rw [h, FunLike.coe_zero, qExpansion_zero] at h1
  simp at h1

end Paper60.CharacterHeckeWork.Hecke567
