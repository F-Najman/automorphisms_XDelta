import Paper60.OpusFour.Table1Mask
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # Weight-one Eisenstein series of level `25` with characters of order `20` and `4`

`ψ` is the Dirichlet character mod `25` with `ψ(2) = ζ = e^{2πi/20}` (`2` is a primitive root
mod `25`), and `ε` the character mod `5` with `ε(2) = ζ⁵ = i`. Elements of
`ℤ[ζ] = ℤ[ζ₅][i]` (`ζ₅ = ζ⁴ = e^{2πi/5}`, `ζ = iζ₅⁴`) are recorded as pairs of quadruples
`((a₀, a₁, a₂, a₃), (b₀, b₁, b₂, b₃)) ↦ Σ aₖζ₅ᵏ + (Σ bₖζ₅ᵏ) i` (`Z20`, `toC20`).

* `E j = 50 · E₁^{1, ψʲ}` (`j` odd, `ψʲ` primitive) and `A a = E₁^{εᵃ, ε²}` (`a` odd) are weight-one
  forms on `Γ₁(25)` with coefficients `tabE j`, `tabA a` (`coeff_E`, `coeff_A`), from Tau Ceti's
  `normalizedCharE1MF`.
* Under `γ ∈ Γ₀(25)` they are multiplied by `ψʲ(d)`, resp. `εᵃ(d)ε²(d)` (`slash_E`, `slash_A`).
* `ψʲ` is primitive when `ψʲ(6) ≠ 1` (`isPrimitive_of_six`): it cannot factor through level `5`. -/

namespace Paper60.OpusBases.T1R3

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open scoped MatrixGroups ModularForm

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### `ℤ[ζ₅]` -/

/-- `ζ₅ = e^{2πi/5}`. -/
def ζ5 : ℂ := exp (2 * (Real.pi : ℂ) * I / (5 : ℕ))

theorem ζ5_prim : IsPrimitiveRoot ζ5 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

theorem ζ5_sum : 1 + ζ5 + ζ5 ^ 2 + ζ5 ^ 3 + ζ5 ^ 4 = 0 := by
  have h := ζ5_prim.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  exact h

/-- `(a, b, c, d) ↦ a + bζ₅ + cζ₅² + dζ₅³`. -/
abbrev Z5 := ℤ × ℤ × ℤ × ℤ

def toC5 (x : Z5) : ℂ := x.1 + x.2.1 * ζ5 + x.2.2.1 * ζ5 ^ 2 + x.2.2.2 * ζ5 ^ 3

/-- Multiplication in `ℤ[ζ₅]` (`ζ₅⁴ = −1 − ζ₅ − ζ₅² − ζ₅³`). -/
def mul5 (x y : Z5) : Z5 :=
  (x.1 * y.1 - (x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1) +
      (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1),
    x.1 * y.2.1 + x.2.1 * y.1 - (x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1) +
      x.2.2.2 * y.2.2.2,
    x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1 -
      (x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1),
    x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1 -
      (x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1))

theorem toC5_mul5 (x y : Z5) : toC5 (mul5 x y) = toC5 x * toC5 y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨e, f, g, h⟩ := y
  simp only [toC5, mul5]
  push_cast
  linear_combination (-((b : ℂ) * h + c * g + d * f) - ((c : ℂ) * h + d * g) * (ζ5 - 1) -
    (d : ℂ) * h * ζ5 * (ζ5 - 1)) * ζ5_sum

theorem toC5_add (x y : Z5) : toC5 (x + y) = toC5 x + toC5 y := by
  simp only [toC5, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem toC5_neg (x : Z5) : toC5 (-x) = -toC5 x := by
  simp only [toC5, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem toC5_sub (x y : Z5) : toC5 (x - y) = toC5 x - toC5 y := by
  rw [sub_eq_add_neg, toC5_add, toC5_neg, ← sub_eq_add_neg]

theorem toC5_zero : toC5 0 = 0 := by
  simp [toC5]

/-! ### `ℤ[ζ] = ℤ[ζ₅][i]` -/

/-- `(x, y) ↦ x + y i`. -/
abbrev Z20 := Z5 × Z5

def toC20 (x : Z20) : ℂ := toC5 x.1 + toC5 x.2 * I

theorem toC20_add (x y : Z20) : toC20 (x + y) = toC20 x + toC20 y := by
  simp only [toC20, Prod.fst_add, Prod.snd_add, toC5_add]
  ring

theorem toC20_zero : toC20 0 = 0 := by simp [toC20, toC5_zero]

theorem toC20_neg (x : Z20) : toC20 (-x) = -toC20 x := by
  simp only [toC20, Prod.fst_neg, Prod.snd_neg, toC5_neg]
  ring

theorem toC20_sum {ι : Type*} (s : Finset ι) (f : ι → Z20) :
    toC20 (∑ i ∈ s, f i) = ∑ i ∈ s, toC20 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC20_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toC20_add, ih]

theorem toC20_nsmul (n : ℕ) (x : Z20) : toC20 (n • x) = n * toC20 x := by
  induction n with
  | zero => simp [toC20_zero]
  | succ n ih => rw [succ_nsmul, toC20_add, ih]; push_cast; ring

theorem toC20_int (a : ℤ) : toC20 ((a, 0, 0, 0), 0) = a := by
  simp [toC20, toC5]

/-- Multiplication in `ℤ[ζ₅][i]`. -/
def mul20 (x y : Z20) : Z20 := (mul5 x.1 y.1 - mul5 x.2 y.2, mul5 x.1 y.2 + mul5 x.2 y.1)

theorem toC20_mul20 (x y : Z20) : toC20 (mul20 x y) = toC20 x * toC20 y := by
  simp only [toC20, mul20, toC5_sub, toC5_add, toC5_mul5]
  linear_combination (-(toC5 x.2 * toC5 y.2)) * I_sq

def one20 : Z20 := ((1, 0, 0, 0), 0)

theorem toC20_one : toC20 one20 = 1 := by simp [toC20, one20, toC5]

/-- `ζ = iζ₅⁴ = e^{2πi/20}`. -/
def zeta : Z20 := (0, (-1, -1, -1, -1))

def ζ : ℂ := toC20 zeta

/-- `ζᵏ` in `ℤ[ζ₅][i]`. -/
def zp : ℕ → Z20
  | 0 => one20
  | k + 1 => mul20 zeta (zp k)

theorem ζ_pow_zp (k : ℕ) : ζ ^ k = toC20 (zp k) := by
  induction k with
  | zero => rw [pow_zero, zp, toC20_one]
  | succ k ih => rw [pow_succ, ih, zp, toC20_mul20, mul_comm]; rfl

theorem ζ_pow_twenty : ζ ^ 20 = 1 := by
  rw [ζ_pow_zp, show zp 20 = one20 by decide +kernel, toC20_one]

theorem ζ_pow_ten : ζ ^ 10 = -1 := by
  rw [ζ_pow_zp, show zp 10 = -one20 by decide +kernel, toC20_neg, toC20_one]

theorem ζ_ne_zero : ζ ≠ 0 := by
  intro h
  have := ζ_pow_twenty
  rw [h] at this
  norm_num at this

theorem ζ_pow_mod (m : ℕ) : ζ ^ m = ζ ^ (m % 20) := by
  conv_lhs => rw [← Nat.mod_add_div m 20]
  rw [pow_add, pow_mul, ζ_pow_twenty, one_pow, mul_one]

/-- `ζᵐ` in `ℤ[ζ₅][i]`, through the period `20`. -/
def zpw (m : ℕ) : Z20 := zp (m % 20)

theorem ζ_pow (m : ℕ) : ζ ^ m = toC20 (zpw m) := by
  rw [ζ_pow_mod, ζ_pow_zp]
  rfl

/-- `ζ⁴ = ζ₅ ≠ 1`. -/
theorem ζ_pow_four_ne_one : ζ ^ 4 ≠ 1 := by
  rw [ζ_pow_zp, show zp 4 = ((0, 1, 0, 0), 0) by decide +kernel]
  have : toC20 ((0, 1, 0, 0), 0) = ζ5 := by simp [toC20, toC5]
  rw [this]
  exact ζ5_prim.ne_one (by norm_num)

/-! ### The characters -/

/-- Discrete logarithm to base `2` modulo `25` (zero on non-units). -/
def dl (r : ℕ) : ℕ :=
  (![0, 0, 1, 7, 2, 0, 8, 5, 3, 14, 0, 16, 9, 19, 6, 0, 4, 13, 15, 18, 0, 12, 17, 11, 10] :
    Fin 25 → ℕ) ⟨r % 25, Nat.mod_lt _ (by norm_num)⟩

/-- Discrete logarithm to base `2` modulo `5`. -/
def dl5 (r : ℕ) : ℕ := (![0, 0, 1, 3, 2] : Fin 5 → ℕ) ⟨r % 5, Nat.mod_lt _ (by norm_num)⟩

def ζu : ℂˣ := Units.mk0 ζ ζ_ne_zero

def psiHom : (ZMod 25)ˣ →* ℂˣ where
  toFun u := ζu ^ dl (u : ZMod 25).val
  map_one' := by
    have : dl ((1 : (ZMod 25)ˣ) : ZMod 25).val = 0 := by decide
    rw [this, pow_zero]
  map_mul' u v := by
    have key : ∀ u v : (ZMod 25)ˣ, dl ((u * v : (ZMod 25)ˣ) : ZMod 25).val % 20 =
        (dl (u : ZMod 25).val + dl (v : ZMod 25).val) % 20 := by decide +kernel
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0]
    rw [ζ_pow_mod, key, ← ζ_pow_mod]

/-- The character modulo `25` of order `20`, `ψ(2) = ζ`. -/
def ψ : DirichletCharacter ℂ 25 := MulChar.ofUnitHom psiHom

def epsHom : (ZMod 5)ˣ →* ℂˣ where
  toFun u := ζu ^ (5 * dl5 (u : ZMod 5).val)
  map_one' := by
    have : 5 * dl5 ((1 : (ZMod 5)ˣ) : ZMod 5).val = 0 := by decide
    rw [this, pow_zero]
  map_mul' u v := by
    have key : ∀ u v : (ZMod 5)ˣ, 5 * dl5 ((u * v : (ZMod 5)ˣ) : ZMod 5).val % 20 =
        (5 * dl5 (u : ZMod 5).val + 5 * dl5 (v : ZMod 5).val) % 20 := by decide +kernel
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0]
    rw [ζ_pow_mod, key, ← ζ_pow_mod]

/-- The character modulo `5` of order `4`, `ε(2) = ζ⁵ = i`. -/
def ε : DirichletCharacter ℂ 5 := MulChar.ofUnitHom epsHom

theorem units_25 : ∀ a : ZMod 25, a.val % 5 ≠ 0 → ∃ b : ZMod 25, a * b = 1 := by decide

theorem units_25' : ∀ u : (ZMod 25)ˣ, (u : ZMod 25).val % 5 ≠ 0 := by decide

theorem ψ_apply (a : ZMod 25) : ψ a = if a.val % 5 = 0 then 0 else ζ ^ dl a.val := by
  by_cases ha : a.val % 5 = 0
  · rw [ite_eq_left ha]
    apply MulChar.map_nonunit
    rintro ⟨u, rfl⟩
    exact units_25' u ha
  · rw [ite_eq_right ha]
    obtain ⟨b, hb⟩ := units_25 a ha
    obtain ⟨u, rfl⟩ : IsUnit a := IsUnit.of_mul_eq_one b hb
    rw [ψ, MulChar.ofUnitHom_coe]
    simp [psiHom, ζu]

theorem ε_apply (a : ZMod 5) : ε a = if a = 0 then 0 else ζ ^ (5 * dl5 a.val) := by
  split_ifs with ha
  · rw [ha]; exact MulChar.map_zero ε
  · obtain ⟨u, rfl⟩ := (Ne.isUnit ha)
    rw [ε, MulChar.ofUnitHom_coe]
    simp [epsHom, ζu]

/-- `ψʲ(d)` in `ℤ[ζ₅][i]`. -/
def chiZ (j d : ℕ) : Z20 := if d % 5 = 0 then 0 else zpw (j * dl d)

/-- `εᵃ(d)` in `ℤ[ζ₅][i]`. -/
def chiE (a d : ℕ) : Z20 := if d % 5 = 0 then 0 else zpw (a * (5 * dl5 d))

theorem dl_mod (d : ℕ) : dl d = dl (d % 25) := by simp [dl]

theorem dl5_mod (d : ℕ) : dl5 d = dl5 (d % 5) := by simp [dl5]

theorem ψpow_natCast (j : ℕ) (hj : j ≠ 0) (d : ℕ) : (ψ ^ j) (d : ZMod 25) = toC20 (chiZ j d) := by
  rw [MulChar.pow_apply' ψ hj, ψ_apply, chiZ, ZMod.val_natCast]
  have h5 : d % 25 % 5 = d % 5 := Nat.mod_mod_of_dvd d (by norm_num)
  rw [h5]
  by_cases hd : d % 5 = 0
  · rw [ite_eq_left hd, ite_eq_left hd, toC20_zero, zero_pow hj]
  · rw [ite_eq_right hd, ite_eq_right hd, ← pow_mul, ζ_pow, ← dl_mod, mul_comm]

theorem εpow_natCast (a : ℕ) (ha : a ≠ 0) (d : ℕ) : (ε ^ a) (d : ZMod 5) = toC20 (chiE a d) := by
  rw [MulChar.pow_apply' ε ha, ε_apply, chiE, ZMod.val_natCast]
  have h0 : ((d : ZMod 5) = 0) ↔ d % 5 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  by_cases hd : d % 5 = 0
  · rw [ite_eq_left (h0.mpr hd), ite_eq_left hd, toC20_zero, zero_pow ha]
  · rw [ite_eq_right (fun h => hd (h0.mp h)), ite_eq_right hd, ← pow_mul, ζ_pow, ← dl5_mod,
      mul_comm]

theorem ψpow_neg_one (j : ℕ) (hj : j % 2 = 1) : (ψ ^ j) (-1) = -1 := by
  have h24 : (-1 : ZMod 25) = ((24 : ℕ) : ZMod 25) := by decide
  rw [h24, ψpow_natCast j (by omega), show chiZ j 24 = zpw (j * 10) by rfl, ← ζ_pow, mul_comm,
    pow_mul, ζ_pow_ten]
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  rw [pow_succ, pow_mul]
  norm_num

theorem εpow_neg_one (a : ℕ) (ha : a ≠ 0) : (ε ^ a) (-1) = (-1) ^ a := by
  have h4 : (-1 : ZMod 5) = ((4 : ℕ) : ZMod 5) := by decide
  rw [h4, εpow_natCast a ha, show chiE a 4 = zpw (a * 10) by rfl, ← ζ_pow, mul_comm, pow_mul,
    ζ_pow_ten]

theorem εpow_isPrimitive (a : ℕ) (h2 : (ε ^ a) 2 ≠ 1) : (ε ^ a).IsPrimitive := by
  apply DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num)
  intro h
  apply h2
  rw [h, MulChar.one_apply (IsUnit.of_mul_eq_one (3 : ZMod 5) (by decide))]

/-- `εᵃ(2) = ζ^{5a}`. -/
theorem εpow_two (a : ℕ) (ha : a ≠ 0) : (ε ^ a) 2 = ζ ^ (5 * a) := by
  rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) by rfl, εpow_natCast a ha,
    show chiE a 2 = zpw (a * 5) by rfl, ← ζ_pow, mul_comm]

theorem ε_isPrimitive : (ε ^ 1).IsPrimitive := by
  apply εpow_isPrimitive
  rw [εpow_two 1 one_ne_zero, ζ_pow_zp, show zp 5 = ((0, 0, 0, 0), (1, 0, 0, 0)) by decide +kernel]
  intro h
  have := congrArg Complex.im h
  simp [toC20, toC5] at this

theorem ε2_isPrimitive : (ε ^ 2).IsPrimitive := by
  apply εpow_isPrimitive
  rw [εpow_two 2 two_ne_zero, ζ_pow_ten]
  norm_num

theorem ε3_isPrimitive : (ε ^ 3).IsPrimitive := by
  apply εpow_isPrimitive
  rw [εpow_two 3 three_ne_zero, ζ_pow_zp,
    show zp 15 = ((0, 0, 0, 0), (-1, 0, 0, 0)) by decide +kernel]
  intro h
  have := congrArg Complex.im h
  simp [toC20, toC5] at this

/-- **Primitivity criterion**: a character mod `25` with `χ(6) ≠ 1` does not factor through
level `5` (`6 ≡ 1 mod 5`), so its conductor is `25`. -/
theorem isPrimitive_of_six (χ : DirichletCharacter ℂ 25) (h6 : χ 6 ≠ 1) : χ.IsPrimitive := by
  have key : ∀ c : ℕ, c ∣ 5 → ∀ (hc : c ∣ 25) (χ₀ : DirichletCharacter ℂ c),
      DirichletCharacter.changeLevel hc χ₀ 6 = 1 := by
    intro c h5 hc χ₀
    have hcop : IsCoprime (6 : ℤ) ((25 : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
    have e := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hc hcop
    push_cast at e
    rw [e]
    have h1 : (6 : ZMod c) = 1 := by
      rcases (Nat.dvd_prime (by norm_num)).mp h5 with rfl | rfl <;> decide
    rw [h1, map_one]
  have hmem : χ.conductor ∈ Nat.divisors 25 :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by norm_num⟩
  rw [show Nat.divisors 25 = {1, 5, 25} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  obtain ⟨hc, χ₀, hχ⟩ := χ.factorsThrough_conductor
  rcases hmem with h | h | h
  · exact absurd (by rw [hχ]; exact key _ (by rw [h]; norm_num) hc χ₀) h6
  · exact absurd (by rw [hχ]; exact key _ (by rw [h]) hc χ₀) h6
  · exact h

/-- `ψʲ(6) = ζ^{8j}`. -/
theorem ψpow_six (j : ℕ) (hj : j ≠ 0) : (ψ ^ j) 6 = ζ ^ (8 * j) := by
  rw [show (6 : ZMod 25) = ((6 : ℕ) : ZMod 25) by rfl, ψpow_natCast j hj,
    show chiZ j 6 = zpw (j * 8) by rfl, ← ζ_pow, mul_comm]

theorem ψpow_isPrimitive (j : ℕ) (hj : Nat.gcd (8 * j) 20 = 4) : (ψ ^ j).IsPrimitive := by
  have hj0 : j ≠ 0 := by rintro rfl; norm_num at hj
  apply isPrimitive_of_six
  rw [ψpow_six j hj0]
  intro h
  apply ζ_pow_four_ne_one
  have := (pow_gcd_eq_one (a := ζ) (m := 8 * j) (n := 20)).mpr ⟨h, ζ_pow_twenty⟩
  rwa [hj] at this

/-! ### The weight-one series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 25).map (mapGL ℝ)

/-- `E j = 50 · E₁^{1, ψʲ}`. -/
def E (j : ℕ) : ModularForm G1 1 :=
  (50 : ℂ) • normalizedCharE1MF (N := 25) (1 : DirichletCharacter ℂ 1) (ψ ^ j) (by norm_num)

/-- `A a = E₁^{εᵃ, ε²}`. -/
def A (a : ℕ) : ModularForm G1 1 :=
  normalizedCharE1MF (N := 25) (ε ^ a) (ε ^ 2) (by norm_num)

/-- `∑_{d ∣ m} ψʲ(d)`. -/
def divZ (j m : ℕ) : Z20 := ∑ d ∈ m.divisors, chiZ j d

/-- `-∑_{a < 25} a ψʲ(a) = 50 · (-B_{1,ψʲ}/2)`. -/
def c0Z (j : ℕ) : Z20 := -∑ a ∈ Finset.range 25, a • chiZ j a

def tabE (j n : ℕ) : Z20 := if n = 0 then c0Z j else (50 : ℕ) • divZ j n

def tabA (a n : ℕ) : Z20 :=
  if n = 0 then 0 else ∑ d ∈ n.divisors, mul20 (chiE a (n / d)) (chiE 2 d)

theorem coeff_E (j : ℕ) (hj : j % 2 = 1) (hprim : (ψ ^ j).IsPrimitive) (n : ℕ) :
    (qExpansion 1 (E j)).coeff n = toC20 (tabE j n) := by
  have hj0 : j ≠ 0 := by omega
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (ψ ^ j) (-1) = -1 := by
    rw [ψpow_neg_one j hj, MulChar.one_apply (isUnit_one.neg)]; ring
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 25), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar hprim, ite_eq_left rfl]
    simp only [show (25 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
    have hB : (ψ ^ j).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 25, (a : ℂ) * toC20 (chiZ j a)) / 25 := by
      have hne : ψ ^ j ≠ 1 := by
        intro h
        have h1 := ψpow_neg_one j hj
        rw [h, MulChar.one_apply (isUnit_one.neg)] at h1
        norm_num at h1
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hne,
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (ψ ^ j) a = toC20 (chiZ j (ZMod.val a)) := by
        rw [← ψpow_natCast j hj0, ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toC20 (chiZ j (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((25 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toC20 (chiZ j (ZMod.val a)) / 25
      push_cast
      ring
    rw [hB, c0Z, toC20_neg, toC20_sum]
    simp_rw [toC20_nsmul]
    ring
  · rw [qExpansion_normalizedCharE1MF_coeff _ _ _ hpar hprim hn, ite_eq_right hn,
      DirichletCharacter.twistedDivisorSum_apply, toC20_nsmul, divZ, toC20_sum,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
      pow_zero, mul_one, ψpow_natCast j hj0]
    push_cast
    ring

theorem coeff_A (a : ℕ) (ha : a % 2 = 1) (hprim : (ε ^ a).IsPrimitive) (n : ℕ) :
    (qExpansion 1 (A a)).coeff n = toC20 (tabA a n) := by
  have ha0 : a ≠ 0 := by omega
  have hpar : (ε ^ a) (-1) * (ε ^ 2) (-1) = -1 := by
    rw [εpow_neg_one a ha0, εpow_neg_one 2 two_ne_zero]
    obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    rw [pow_succ, pow_mul]
    norm_num
  rw [A, tabA]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar ε2_isPrimitive, ite_eq_left rfl,
      toC20_zero]
    simp
  · rw [qExpansion_normalizedCharE1MF_coeff _ _ _ hpar ε2_isPrimitive hn, ite_eq_right hn,
      DirichletCharacter.twistedDivisorSum_apply, toC20_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [toC20_mul20, ← εpow_natCast a ha0, ← εpow_natCast 2 two_ne_zero]
    ring

/-! ### Transformation under `Γ₀(25)` -/

/-- The lower-right entry of `γ`, modulo `25`. -/
def dd (γ : SL(2, ℤ)) : ZMod 25 := ((γ 1 1 : ℤ) : ZMod 25)

theorem slash_E (j : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 25) :
    ⇑(E j) ∣[(1 : ℤ)] mapGL ℝ γ = (ψ ^ j) (dd γ) • ⇑(E j) := by
  let g : Gamma0 25 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (50 : ℂ)
    (normalizedCharE1MF_mem_modFormCharSpace (N := 25) (1 : DirichletCharacter ℂ 1) (ψ ^ j)
      (by norm_num))
  have h1 := coe_diamondOp 1 ((Gamma0Map 25).toHomUnits g) g rfl (E j)
  change ⇑(E j) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 25).toHomUnits g : (ZMod 25)ˣ) : ZMod 25) = ((γ 1 1 : ℤ) : ZMod 25) :=
    rfl
  rw [hd, ZMod.cast_id', id]
  rfl

/-- The lower-right entry of `γ`, modulo `5`. -/
def dd5 (γ : SL(2, ℤ)) : ZMod 5 := ((γ 1 1 : ℤ) : ZMod 5)

theorem slash_A (a : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 25) :
    ⇑(A a) ∣[(1 : ℤ)] mapGL ℝ γ = ((ε ^ a) (dd5 γ) * (ε ^ 2) (dd5 γ)) • ⇑(A a) := by
  let g : Gamma0 25 := ⟨γ, hγ⟩
  have hmem := normalizedCharE1MF_mem_modFormCharSpace (N := 25) (ε ^ a) (ε ^ 2) (by norm_num)
  have h1 := coe_diamondOp 1 ((Gamma0Map 25).toHomUnits g) g rfl (A a)
  change ⇑(A a) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, A, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hd : (((Gamma0Map 25).toHomUnits g : (ZMod 25)ˣ) : ZMod 25) = ((γ 1 1 : ℤ) : ZMod 25) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 5 ∣ 25)]
  rfl

/-! ### `Γ_Δ(25)` -/

/-- The residues of `Δ = {1, 7, 18, 24}` (Table 1, row 3). -/
def S3 : Finset (ZMod 25) := {1, 7, 18, 24}

theorem mem_H_iff (γ : SL(2, ℤ)) (hγ : γ ∈ OpusFour.Table1Mask.T1Row3.H) :
    γ ∈ Gamma0 25 ∧ ((γ 1 1 : ℤ) : ZMod 25) ∈ S3 := by
  refine ⟨gammaDelta_le_gamma0 25 _ hγ, ?_⟩
  obtain ⟨-, u, hu, he⟩ := mem_gammaDelta_entries_iff.mp hγ
  rw [OpusFour.Table1Mask.T1Row3.Da_eq, IndependentWork.GenusEnumeration.mem_maskSub] at hu
  have key : ∀ x : ZMod 25, (17039490 : ℕ).testBit x.val = true → x ∈ S3 := by decide +kernel
  rw [← he]
  exact key _ hu

/-- The value of the character of `E j · A a` at `d`, in `ℤ[ζ₅][i]`. -/
def prodChar (j a d : ℕ) : Z20 := mul20 (chiZ j d) (mul20 (chiE a d) (chiE 2 d))

/-- The residues of `Δ`, as natural numbers. -/
theorem S3_val : ∀ x : ZMod 25, x ∈ S3 → x.val ∈ ([1, 7, 18, 24] : List ℕ) := by decide

/-- **The products have trivial character on `Δ`** when the table `prodChar j a` is `1` on `Δ`. -/
theorem char_mul (j a : ℕ) (hj : j ≠ 0) (ha : a ≠ 0)
    (hΔ : ∀ d ∈ ([1, 7, 18, 24] : List ℕ), prodChar j a d = one20) (γ : SL(2, ℤ))
    (hγ : γ ∈ OpusFour.Table1Mask.T1Row3.H) :
    (ψ ^ j) (dd γ) * ((ε ^ a) (dd5 γ) * (ε ^ 2) (dd5 γ)) = 1 := by
  have hS := (mem_H_iff γ hγ).2
  have h1 := hΔ _ (S3_val _ hS)
  have hdd : dd γ = (((dd γ).val : ℕ) : ZMod 25) := (ZMod.natCast_zmod_val _).symm
  have hdd5 : dd5 γ = (((dd γ).val : ℕ) : ZMod 5) := by
    rw [dd5, dd, ← ZMod.cast_intCast (show 5 ∣ 25 by norm_num) (γ 1 1), ZMod.cast_eq_val]
  rw [hdd5, hdd, ψpow_natCast j hj, εpow_natCast a ha, εpow_natCast 2 two_ne_zero,
    ← toC20_mul20, ← toC20_mul20, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [show mul20 (chiZ j (dd γ).val) (mul20 (chiE a (dd γ).val) (chiE 2 (dd γ).val)) =
    prodChar j a (dd γ).val from rfl]
  rw [show (dd γ) = ((γ 1 1 : ℤ) : ZMod 25) from rfl, h1, toC20_one]

end

end Paper60.OpusBases.T1R3

#print axioms Paper60.OpusBases.T1R3.coeff_E
#print axioms Paper60.OpusBases.T1R3.coeff_A
#print axioms Paper60.OpusBases.T1R3.slash_E
#print axioms Paper60.OpusBases.T1R3.slash_A
#print axioms Paper60.OpusBases.T1R3.ψpow_isPrimitive
#print axioms Paper60.OpusBases.T1R3.char_mul
