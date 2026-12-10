import Paper60.NextCountsWork.L21Genus
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # Weight-one Eisenstein series of level `21` with a sextic character mod `7`

`χ` is the Dirichlet character mod `7` with `χ(3) = ζ₆ = 1 + ω`, `ω = (-1 + √-3)/2`.  For odd
`j` and `t ∈ {1, 3}`, `E j t = 14 · E₁^{1, χʲ}(t τ)`, a weight-one form on `Γ₁(21)` whose
`q`-expansion has coefficients in `ℤ[ω]`; we record them exactly as pairs `(a, b) ↦ a + b ω`. -/

namespace Paper60.L21

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### `ℤ[ω]` as pairs of integers -/

/-- `ω = (-1 + √-3)/2`. -/
def ω : ℂ := (-1 + I * Real.sqrt 3) / 2

theorem ω_sq : ω ^ 2 = -ω - 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold ω
  linear_combination ((((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 / 4) * I_sq - (1 / 4 : ℂ) * h3

/-- `(a, b) ↦ a + b ω`. -/
def toC : ℤ × ℤ →+ ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * ω
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

theorem toC_apply (p : ℤ × ℤ) : toC p = (p.1 : ℂ) + (p.2 : ℂ) * ω := rfl

/-- Multiplication in `ℤ[ω]`. -/
def wmul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

theorem toC_wmul (x y : ℤ × ℤ) : toC (wmul x y) = toC x * toC y := by
  simp only [toC_apply, wmul]
  push_cast
  linear_combination (-(x.2 : ℂ) * y.2) * ω_sq

theorem toC_nsmul (n : ℕ) (x : ℤ × ℤ) : toC (n • x) = n * toC x := by
  rw [map_nsmul, nsmul_eq_mul]

/-! ### The character -/

def ζ : ℂ := 1 + ω

theorem ζ_sq : ζ ^ 2 = ω := by unfold ζ; linear_combination ω_sq

theorem ζ_cube : ζ ^ 3 = -1 := by
  rw [pow_succ, ζ_sq]; unfold ζ; linear_combination ω_sq

theorem ζ_six : ζ ^ 6 = 1 := by
  rw [show 6 = 3 * 2 by rfl, pow_mul, ζ_cube]; norm_num

theorem ζ_ne_zero : ζ ≠ 0 := by
  intro h
  have := ζ_six
  rw [h] at this
  norm_num at this

theorem ζ_pow_mod (m : ℕ) : ζ ^ m = ζ ^ (m % 6) := by
  conv_lhs => rw [← Nat.mod_add_div m 6]
  rw [pow_add, pow_mul, ζ_six, one_pow, mul_one]

/-- The table of `ζ^m` in `ℤ[ω]`. -/
def zpW (m : ℕ) : ℤ × ℤ :=
  (![(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)] : Fin 6 → ℤ × ℤ) ⟨m % 6, Nat.mod_lt _ (by norm_num)⟩

theorem ζ_pow (m : ℕ) : ζ ^ m = toC (zpW m) := by
  rw [ζ_pow_mod]
  have h : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hz : zpW m = zpW (m % 6) := by simp [zpW]
  rw [hz]
  generalize m % 6 = r at h ⊢
  interval_cases r
  · simp [zpW, toC_apply]
  · simp [zpW, toC_apply, ζ]
  · rw [ζ_sq]; simp [zpW, toC_apply]
  · rw [ζ_cube]; simp [zpW, toC_apply]
  · rw [show ζ ^ 4 = ζ * ζ ^ 3 by ring, ζ_cube]; simp [zpW, toC_apply, ζ]; ring
  · rw [show ζ ^ 5 = ζ ^ 2 * ζ ^ 3 by ring, ζ_sq, ζ_cube]; simp [zpW, toC_apply]

/-- Discrete logarithm to base `3` modulo `7`. -/
def dlN (r : ℕ) : ℕ := (![0, 0, 2, 1, 4, 5, 3] : Fin 7 → ℕ) ⟨r % 7, Nat.mod_lt _ (by norm_num)⟩

def ζu : ℂˣ := Units.mk0 ζ ζ_ne_zero

def chiHom : (ZMod 7)ˣ →* ℂˣ where
  toFun u := ζu ^ dlN (u : ZMod 7).val
  map_one' := by
    have : dlN ((1 : (ZMod 7)ˣ) : ZMod 7).val = 0 := by decide
    rw [this, pow_zero]
  map_mul' u v := by
    have key : ∀ u v : (ZMod 7)ˣ, dlN ((u * v : (ZMod 7)ˣ) : ZMod 7).val % 6 =
        (dlN (u : ZMod 7).val + dlN (v : ZMod 7).val) % 6 := by decide
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0]
    rw [ζ_pow_mod, key, ← ζ_pow_mod]

/-- The sextic character modulo `7`. -/
def χ : DirichletCharacter ℂ 7 := MulChar.ofUnitHom chiHom

theorem χ_apply (a : ZMod 7) : χ a = if a = 0 then 0 else ζ ^ dlN a.val := by
  split_ifs with ha
  · rw [ha]; exact MulChar.map_zero χ
  · obtain ⟨u, rfl⟩ := (Ne.isUnit ha)
    rw [χ, MulChar.ofUnitHom_coe]
    simp [chiHom, ζu]

theorem χpow_apply (j : ℕ) (hj : j ≠ 0) (a : ZMod 7) :
    (χ ^ j) a = if a = 0 then 0 else ζ ^ (j * dlN a.val) := by
  rw [MulChar.pow_apply' χ hj, χ_apply]
  split_ifs
  · exact zero_pow hj
  · rw [← pow_mul, mul_comm]

/-- `χʲ(d)` in `ℤ[ω]`. -/
def chiW (j d : ℕ) : ℤ × ℤ := if d % 7 = 0 then 0 else zpW (j * dlN d)

theorem dlN_mod (d : ℕ) : dlN d = dlN (d % 7) := by simp [dlN]

theorem χpow_natCast (j : ℕ) (hj : j ≠ 0) (d : ℕ) : (χ ^ j) (d : ZMod 7) = toC (chiW j d) := by
  rw [χpow_apply j hj, chiW, ZMod.val_natCast]
  have h0 : ((d : ZMod 7) = 0) ↔ d % 7 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  by_cases hd : d % 7 = 0
  · rw [if_pos (h0.mpr hd), if_pos hd, map_zero]
  · rw [if_neg (fun h => hd (h0.mp h)), if_neg hd, ζ_pow, dlN_mod d]

theorem χpow_neg_one (j : ℕ) (hj : j % 2 = 1) : (χ ^ j) (-1) = -1 := by
  have h6 : (-1 : ZMod 7) = ((6 : ℕ) : ZMod 7) := by decide
  rw [h6, χpow_natCast j (by omega)]
  have : chiW j 6 = zpW (j * 3) := by simp [chiW, dlN]
  rw [this, ← ζ_pow, mul_comm, pow_mul, ζ_cube]
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  rw [pow_succ, pow_mul]; norm_num

theorem χpow_ne_one (j : ℕ) (hj : j % 6 ≠ 0) : χ ^ j ≠ 1 := by
  intro h
  have h3 : (χ ^ j) ((3 : ℕ) : ZMod 7) = (1 : DirichletCharacter ℂ 7) ((3 : ℕ) : ZMod 7) := by
    rw [h]
  rw [χpow_natCast j (by omega), MulChar.one_apply (by decide)] at h3
  have hz : chiW j 3 = zpW j := by simp [chiW, dlN]
  rw [hz] at h3
  have h4 : zpW j ≠ (1, 0) := by
    have hr : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have : zpW j = zpW (j % 6) := by simp [zpW]
    rw [this]
    generalize j % 6 = r at hr hj
    interval_cases r <;> simp_all [zpW]
  apply h4
  have hinj : ∀ p : ℤ × ℤ, toC p = 1 → p = (1, 0) := by
    intro p hp
    rw [toC_apply] at hp
    have him := congrArg Complex.im hp
    have hre := congrArg Complex.re hp
    simp [ω] at him hre
    have hb' : p.2 = 0 := by exact_mod_cast him
    simp [hb'] at hre
    have ha : p.1 = 1 := by exact_mod_cast hre
    exact Prod.ext ha hb'
  exact hinj _ h3

theorem χpow_isPrimitive (j : ℕ) (hj : j % 6 ≠ 0) : (χ ^ j).IsPrimitive :=
  DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num) (χpow_ne_one j hj)

/-! ### The forms -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 21).map (mapGL ℝ)

theorem dvd_t (t : ℕ) (ht : t = 1 ∨ t = 3) : t * (1 * 7) ∣ 21 := by
  rcases ht with rfl | rfl <;> decide

/-- `E j t = 14 · E₁^{1, χʲ}(t τ)`. -/
def E (j t : ℕ) (ht : t = 1 ∨ t = 3) : ModularForm G1 1 :=
  (14 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) (χ ^ j) t (dvd_t t ht)

/-- `∑_{d ∣ m} χʲ(d)`. -/
def divW (j m : ℕ) : ℤ × ℤ := ∑ d ∈ m.divisors, chiW j d

/-- `-∑_{a < 7} a χʲ(a) = 14 · (-B_{1,χʲ}/2)`. -/
def c0W (j : ℕ) : ℤ × ℤ := -∑ a ∈ Finset.range 7, a • chiW j a

def tabE (j t n : ℕ) : ℤ × ℤ :=
  if n = 0 then c0W j else if n % t = 0 then (14 : ℕ) • divW j (n / t) else 0

theorem coeff_E (j t : ℕ) (ht : t = 1 ∨ t = 3) (hj : j % 2 = 1) (hj6 : j % 6 ≠ 0) (n : ℕ) :
    (qExpansion 1 (E j t ht)).coeff n = toC (tabE j t n) := by
  have hj0 : j ≠ 0 := by omega
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (χ ^ j) (-1) = -1 := by
    rw [χpow_neg_one j hj, MulChar.one_apply (isUnit_one.neg)]; ring
  have hprim := χpow_isPrimitive j hj6
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 21), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ hpar hprim, if_pos rfl]
    simp only [show (7 : ℕ) ≠ 1 by norm_num, if_false, zero_add, if_true]
    have hB : (χ ^ j).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 7, (a : ℂ) * toC (chiW j a)) / 7 := by
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (χpow_ne_one j hj6),
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (χ ^ j) a = toC (chiW j (ZMod.val a)) := by
        rw [← χpow_natCast j hj0, ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toC (chiW j (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((7 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toC (chiW j (ZMod.val a)) / 7
      push_cast
      ring
    rw [hB, c0W, map_neg, map_sum]
    simp_rw [map_nsmul, nsmul_eq_mul]
    ring
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ hpar hprim hn, if_neg hn]
    by_cases hdvd : t ∣ n
    · rw [if_pos hdvd, if_pos (Nat.mod_eq_zero_of_dvd hdvd),
        DirichletCharacter.twistedDivisorSum_apply, map_nsmul, nsmul_eq_mul, divW, map_sum,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
        pow_zero, mul_one, χpow_natCast j hj0]
      push_cast
      ring
    · rw [if_neg hdvd, if_neg (fun h => hdvd (Nat.dvd_of_mod_eq_zero h)), map_zero, mul_zero]

/-! ### Transformation under `Γ_Δ(21)` -/

/-- The sign `χ(d) = ±1` of `γ ∈ Γ_Δ(21)`. -/
def sgn (γ : SL(2, ℤ)) : ℂ := if ((γ 1 1 : ℤ) : ZMod 7) = 1 then 1 else -1

theorem sgn_sq (γ : SL(2, ℤ)) : sgn γ ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem slash_E (j t : ℕ) (ht : t = 1 ∨ t = 3) (hj : j % 2 = 1) (γ : SL(2, ℤ)) (hγ : γ ∈ H) :
    ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • ⇑(E j t ht) := by
  have hγ0 : γ ∈ Gamma0 21 := H_le hγ
  let g : Gamma0 21 := ⟨γ, hγ0⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (14 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) (χ ^ j)
      (dvd_t t ht))
  have h1 := coe_diamondOp 1 ((Gamma0Map 21).toHomUnits g) g rfl (E j t ht)
  change ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 21).toHomUnits g : (ZMod 21)ˣ) : ZMod 21) = ((γ 1 1 : ℤ) : ZMod 21) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 7 ∣ 21)]
  have hsq : ((γ 1 1 : ℤ) : ZMod 7) ^ 2 = 1 := by
    have h := congrArg (ZMod.castHom (by norm_num : 7 ∣ 21) (ZMod 7)) (residues_of_mem hγ).1
    simpa using h
  have hcases : ∀ x : ZMod 7, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide
  unfold sgn
  rcases hcases _ hsq with h | h
  · rw [h, if_pos rfl, MulChar.map_one]
  · rw [h, if_neg (by decide), χpow_neg_one j hj]

end

end Paper60.L21

#print axioms Paper60.L21.coeff_E
#print axioms Paper60.L21.slash_E
