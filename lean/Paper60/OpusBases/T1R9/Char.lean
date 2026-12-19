import Paper60.OpusBases.T1R3.Char

/-! # Weight-one Eisenstein series of level `31` with characters of order `10`

`φ` is the Dirichlet character mod `31` with `φ(3) = ζ₁₀ = −ζ₅³` (`3` is a primitive root mod
`31`). Its values lie in `ℤ[ζ₅]`, recorded as quadruples (`T1R3.Z5`, `T1R3.toC5`).

* For odd `j`, `φʲ(−1) = −1` and `φʲ` is primitive (`31` is prime).
* `E j = 62 · E₁^{1, φʲ}` is a weight-one form on `Γ₁(31)` with coefficients `tabE j`:
  `−Σ_{a < 31} a φʲ(a)` at `n = 0` and `62 Σ_{d ∣ n} φʲ(d)` for `n ≥ 1` (`coeff_E`).
* Under `γ ∈ Γ₀(31)` it is multiplied by `φʲ(d)` (`slash_E`). -/

namespace Paper60.OpusBases.T1R9

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open Paper60.OpusBases.T1R3 (Z5 toC5 mul5 ζ5 ζ5_prim ζ5_sum toC5_mul5 toC5_add toC5_neg toC5_sub
  toC5_zero)
open scoped MatrixGroups ModularForm

noncomputable section

local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩

theorem toC5_sum {ι : Type*} (s : Finset ι) (f : ι → Z5) :
    toC5 (∑ i ∈ s, f i) = ∑ i ∈ s, toC5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC5_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toC5_add, ih]

theorem toC5_nsmul (n : ℕ) (x : Z5) : toC5 (n • x) = n * toC5 x := by
  induction n with
  | zero => simp [toC5_zero]
  | succ n ih => rw [succ_nsmul, toC5_add, ih]; push_cast; ring

theorem toC5_zsmul (n : ℤ) (x : Z5) : toC5 (n • x) = n * toC5 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp [toC5]
  ring

def one5 : Z5 := (1, 0, 0, 0)

theorem toC5_one : toC5 one5 = 1 := by simp [toC5, one5]

theorem toC5_int (a : ℤ) : toC5 (a, 0, 0, 0) = a := by simp [toC5]

/-- `ζ₁₀ = −ζ₅³`. -/
def zeta : Z5 := (0, 0, 0, -1)

def ζ : ℂ := toC5 zeta

/-- `ζᵏ` in `ℤ[ζ₅]`. -/
def zp : ℕ → Z5
  | 0 => one5
  | k + 1 => mul5 zeta (zp k)

theorem ζ_pow_zp (k : ℕ) : ζ ^ k = toC5 (zp k) := by
  induction k with
  | zero => rw [pow_zero, zp, toC5_one]
  | succ k ih => rw [pow_succ, ih, zp, toC5_mul5, mul_comm]; rfl

theorem ζ_pow_ten : ζ ^ 10 = 1 := by
  rw [ζ_pow_zp, show zp 10 = one5 by decide +kernel, toC5_one]

theorem ζ_pow_five : ζ ^ 5 = -1 := by
  rw [ζ_pow_zp, show zp 5 = -one5 by decide +kernel, toC5_neg, toC5_one]

theorem ζ_ne_zero : ζ ≠ 0 := by
  intro h
  have := ζ_pow_ten
  rw [h] at this
  norm_num at this

theorem ζ_pow_mod (m : ℕ) : ζ ^ m = ζ ^ (m % 10) := by
  conv_lhs => rw [← Nat.mod_add_div m 10]
  rw [pow_add, pow_mul, ζ_pow_ten, one_pow, mul_one]

/-- `ζᵐ` in `ℤ[ζ₅]`, through the period `10`. -/
def zpw (m : ℕ) : Z5 := zp (m % 10)

theorem ζ_pow (m : ℕ) : ζ ^ m = toC5 (zpw m) := by
  rw [ζ_pow_mod, ζ_pow_zp]
  rfl

/-! ### The character -/

/-- Discrete logarithm to base `3` modulo `31` (zero on `0`). -/
def dl (r : ℕ) : ℕ :=
  (![0, 0, 24, 1, 18, 20, 25, 28, 12, 2, 14, 23, 19, 11, 22, 21, 6, 7, 26, 4, 8, 29, 17, 27, 13,
    10, 5, 3, 16, 9, 15] : Fin 31 → ℕ) ⟨r % 31, Nat.mod_lt _ (by norm_num)⟩

def ζu : ℂˣ := Units.mk0 ζ ζ_ne_zero

def phiHom : (ZMod 31)ˣ →* ℂˣ where
  toFun u := ζu ^ dl (u : ZMod 31).val
  map_one' := by
    have : dl ((1 : (ZMod 31)ˣ) : ZMod 31).val = 0 := by decide
    rw [this, pow_zero]
  map_mul' u v := by
    have key : ∀ u v : (ZMod 31)ˣ, dl ((u * v : (ZMod 31)ˣ) : ZMod 31).val % 10 =
        (dl (u : ZMod 31).val + dl (v : ZMod 31).val) % 10 := by decide +kernel
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0]
    rw [ζ_pow_mod, key, ← ζ_pow_mod]

/-- The character modulo `31` of order `10`, `φ(3) = ζ₁₀`. -/
def φ : DirichletCharacter ℂ 31 := MulChar.ofUnitHom phiHom

theorem units_31 : ∀ a : ZMod 31, a ≠ 0 → ∃ b : ZMod 31, a * b = 1 := by decide

theorem φ_apply (a : ZMod 31) : φ a = if a = 0 then 0 else ζ ^ dl a.val := by
  by_cases ha : a = 0
  · rw [if_pos ha, ha]
    exact MulChar.map_zero φ
  · rw [if_neg ha]
    obtain ⟨b, hb⟩ := units_31 a ha
    obtain ⟨u, rfl⟩ : IsUnit a := IsUnit.of_mul_eq_one b hb
    rw [φ, MulChar.ofUnitHom_coe]
    simp [phiHom, ζu]

/-- `φʲ(d)` in `ℤ[ζ₅]`. -/
def chiZ (j d : ℕ) : Z5 := if d % 31 = 0 then 0 else zpw (j * dl d)

theorem dl_mod (d : ℕ) : dl d = dl (d % 31) := by simp [dl]

theorem φpow_natCast (j : ℕ) (hj : j ≠ 0) (d : ℕ) : (φ ^ j) (d : ZMod 31) = toC5 (chiZ j d) := by
  rw [MulChar.pow_apply' φ hj, φ_apply, chiZ, ZMod.val_natCast]
  have h0 : ((d : ZMod 31) = 0) ↔ d % 31 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  by_cases hd : d % 31 = 0
  · rw [if_pos (h0.mpr hd), if_pos hd, toC5_zero, zero_pow hj]
  · rw [if_neg (fun h => hd (h0.mp h)), if_neg hd, ← pow_mul, ζ_pow, ← dl_mod, mul_comm]

theorem φpow_neg_one (j : ℕ) (hj : j % 2 = 1) : (φ ^ j) (-1) = -1 := by
  have h30 : (-1 : ZMod 31) = ((30 : ℕ) : ZMod 31) := by decide
  rw [h30, φpow_natCast j (by omega), show chiZ j 30 = zpw (j * 15) by rfl, ← ζ_pow, pow_mul]
  rw [show ζ ^ j = ζ ^ (j % 10) from ζ_pow_mod j]
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  rw [← pow_mul, show (2 * m + 1) % 10 * 15 = 5 * (3 * ((2 * m + 1) % 10)) by ring, pow_mul,
    ζ_pow_five]
  have : (3 * ((2 * m + 1) % 10)) % 2 = 1 := by omega
  obtain ⟨t, ht⟩ : ∃ t, 3 * ((2 * m + 1) % 10) = 2 * t + 1 := ⟨_, (Nat.div_add_mod _ 2).symm.trans
    (by rw [this])⟩
  rw [ht, pow_succ, pow_mul]
  norm_num

theorem φpow_isPrimitive (j : ℕ) (hj : j % 2 = 1) : (φ ^ j).IsPrimitive := by
  apply DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num)
  intro h
  have h1 := φpow_neg_one j hj
  rw [h, MulChar.one_apply (isUnit_one.neg)] at h1
  norm_num at h1

/-! ### The weight-one series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 31).map (mapGL ℝ)

/-- `E j = 62 · E₁^{1, φʲ}`. -/
def E (j : ℕ) : ModularForm G1 1 :=
  (62 : ℂ) • normalizedCharE1MF (N := 31) (1 : DirichletCharacter ℂ 1) (φ ^ j) (by norm_num)

/-- `∑_{d ∣ m} φʲ(d)`. -/
def divZ (j m : ℕ) : Z5 := ∑ d ∈ m.divisors, chiZ j d

/-- `−∑_{a < 31} a φʲ(a) = 62 · (−B_{1,φʲ}/2)`. -/
def c0Z (j : ℕ) : Z5 := -∑ a ∈ Finset.range 31, a • chiZ j a

def tabE (j n : ℕ) : Z5 := if n = 0 then c0Z j else (62 : ℕ) • divZ j n

theorem coeff_E (j : ℕ) (hj : j % 2 = 1) (n : ℕ) :
    (qExpansion 1 (E j)).coeff n = toC5 (tabE j n) := by
  have hj0 : j ≠ 0 := by omega
  have hprim := φpow_isPrimitive j hj
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (φ ^ j) (-1) = -1 := by
    rw [φpow_neg_one j hj, MulChar.one_apply (isUnit_one.neg)]; ring
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 31), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar hprim, if_pos rfl]
    simp only [show (31 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
    have hB : (φ ^ j).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 31, (a : ℂ) * toC5 (chiZ j a)) / 31 := by
      have hne : φ ^ j ≠ 1 := by
        intro h
        have h1 := φpow_neg_one j hj
        rw [h, MulChar.one_apply (isUnit_one.neg)] at h1
        norm_num at h1
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hne,
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (φ ^ j) a = toC5 (chiZ j (ZMod.val a)) := by
        rw [← φpow_natCast j hj0, ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toC5 (chiZ j (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((31 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toC5 (chiZ j (ZMod.val a)) / 31
      push_cast
      ring
    rw [hB, c0Z, toC5_neg, toC5_sum]
    simp_rw [toC5_nsmul]
    ring
  · rw [qExpansion_normalizedCharE1MF_coeff _ _ _ hpar hprim hn, if_neg hn,
      DirichletCharacter.twistedDivisorSum_apply, toC5_nsmul, divZ, toC5_sum,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
      pow_zero, mul_one, φpow_natCast j hj0]
    push_cast
    ring

/-! ### Transformation under `Γ₀(31)` -/

/-- The lower-right entry of `γ`, modulo `31`. -/
def dd (γ : SL(2, ℤ)) : ZMod 31 := ((γ 1 1 : ℤ) : ZMod 31)

theorem slash_E (j : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) :
    ⇑(E j) ∣[(1 : ℤ)] mapGL ℝ γ = (φ ^ j) (dd γ) • ⇑(E j) := by
  let g : Gamma0 31 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (62 : ℂ)
    (normalizedCharE1MF_mem_modFormCharSpace (N := 31) (1 : DirichletCharacter ℂ 1) (φ ^ j)
      (by norm_num))
  have h1 := coe_diamondOp 1 ((Gamma0Map 31).toHomUnits g) g rfl (E j)
  change ⇑(E j) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 31).toHomUnits g : (ZMod 31)ˣ) : ZMod 31) = ((γ 1 1 : ℤ) : ZMod 31) :=
    rfl
  rw [hd, ZMod.cast_id', id]
  rfl

end

end Paper60.OpusBases.T1R9
