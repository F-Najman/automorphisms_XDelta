import Paper60.NextCountsWork.L21Eis
import Paper60.Row40Hecke.MinusChars

/-! # Weight-one Eisenstein series of level `36` with characters of order dividing six

All characters here take values in the sixth roots of unity `ζᵉ`, `ζ = 1 + ω = e^{πi/3}` (`L21`).
A character modulo `m` is given by an exponent function `e` (`mkChar m e`): its value at a unit `r`
is `ζ^{e r}`, recorded in `ℤ[ω]` (pairs `(a, b) ↦ a + bω`) by the table `chT m e`. The characters
are `χ₋₃` (mod 3), `χ₋₄` (mod 4), `χ₁₂ = χ₋₃χ₋₄` (mod 12), the cubic `ψ` mod 9 with `ψ(2) = ω`
and `ψ̄`, and `κ = χ₋₄ψ`, `κ̄ = χ₋₄ψ̄` (mod 36). All are primitive.

The five weight-one series on `Γ₁(36)` (`S`) are `A₁ = 72·E₁^{1,κ}`, `A₂ = 72·E₁^{1,κ̄}`,
`B = E₁^{χ₋₃,χ₁₂}`, `C₁ = E₁^{χ₋₄,ψ}`, `C₂ = E₁^{χ₋₄,ψ̄}` (Tau Ceti's `normalizedCharE1MF`, at the
natural level `u v = 36`). Their coefficients are the tables `tabE k` (`coeff_S`); under
`γ ∈ Γ₀(36)` they are multiplied by `α(d)β(d)`, `d = γ₁₁` (`slash_S`); and their constant terms
vanish at the cusps listed in `vanS` (`ct_S`, from Tau Ceti's `constantTermAt_charE1MF`). -/

namespace Paper60.OpusBases.T1R12

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm
open Paper60.L21 (ω toC wmul toC_wmul ω_sq toC_apply ζ ζu ζ_ne_zero ζ_pow ζ_pow_mod ζ_six zpW)
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### Characters with values in the sixth roots of unity -/

/-- The table of a character: `ζ^{e n}` if `n` is prime to `m`, else `0`. -/
def chT (m : ℕ) (e : ℕ → ℕ) (n : ℕ) : ℤ × ℤ := if Nat.Coprime n m then zpW (e n) else 0

/-- The homomorphism `r ↦ ζ^{e r}` on the units modulo `m`. -/
def chHom (m : ℕ) [NeZero m] (e : ℕ → ℕ) (h1 : e (1 : ZMod m).val % 6 = 0)
    (hm : ∀ u v : (ZMod m)ˣ, e ((u * v : (ZMod m)ˣ) : ZMod m).val % 6 =
      (e (u : ZMod m).val + e (v : ZMod m).val) % 6) : (ZMod m)ˣ →* ℂˣ where
  toFun u := ζu ^ e (u : ZMod m).val
  map_one' := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0, Units.val_one]
    rw [ζ_pow_mod, h1, pow_zero]
  map_mul' u v := by
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0]
    rw [ζ_pow_mod, hm, ← ζ_pow_mod]

/-- The character modulo `m` with exponent function `e`. -/
def mkChar (m : ℕ) [NeZero m] (e : ℕ → ℕ) (h1 : e (1 : ZMod m).val % 6 = 0)
    (hm : ∀ u v : (ZMod m)ˣ, e ((u * v : (ZMod m)ˣ) : ZMod m).val % 6 =
      (e (u : ZMod m).val + e (v : ZMod m).val) % 6) : DirichletCharacter ℂ m :=
  MulChar.ofUnitHom (chHom m e h1 hm)

theorem mkChar_natCast (m : ℕ) [NeZero m] (e : ℕ → ℕ) (h1 hm) (he : ∀ n, e (n % m) = e n)
    (n : ℕ) : mkChar m e h1 hm (n : ZMod m) = toC (chT m e n) := by
  rw [chT]
  by_cases hc : Nat.Coprime n m
  · rw [ite_eq_left hc]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n m).mpr hc
    rw [← hu, mkChar, MulChar.ofUnitHom_coe]
    change ζ ^ e (u : ZMod m).val = _
    rw [hu, ZMod.val_natCast, he, ζ_pow]
  · rw [ite_eq_right hc, map_zero]
    exact MulChar.map_nonunit _ (fun h ↦ hc ((ZMod.isUnit_iff_coprime n m).mp h))

/-- `toC p = 1` only for `p = 1`. -/
theorem toC_eq_one {p : ℤ × ℤ} (hp : toC p = 1) : p = (1, 0) := by
  rw [toC_apply] at hp
  have him := congrArg Complex.im hp
  have hre := congrArg Complex.re hp
  simp [ω] at him hre
  have hb : p.2 = 0 := by exact_mod_cast him
  simp [hb] at hre
  have ha : p.1 = 1 := by exact_mod_cast hre
  exact Prod.ext ha hb

theorem toC_zpW_ne_one {k : ℕ} (hk : k % 6 ≠ 0) : toC (zpW k) ≠ 1 := by
  intro h
  have h1 := toC_eq_one h
  have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hz : zpW k = zpW (k % 6) := by simp [zpW]
  rw [hz] at h1
  generalize k % 6 = r at hr hk h1
  interval_cases r <;> simp_all [zpW]

theorem toC_one_zero : toC (1, 0) = 1 := by simp [toC_apply]

theorem toC_neg_one : toC (-1, 0) = -1 := by simp [toC_apply]

/-! ### The exponent functions -/

/-- Discrete logarithm to base `2` modulo `9`. -/
def dl9 (r : ℕ) : ℕ :=
  (![0, 0, 1, 0, 2, 5, 0, 4, 3] : Fin 9 → ℕ) ⟨r % 9, Nat.mod_lt _ (by norm_num)⟩

def e3 (r : ℕ) : ℕ := if r % 3 = 2 then 3 else 0
def e4 (r : ℕ) : ℕ := if r % 4 = 3 then 3 else 0
def e12 (r : ℕ) : ℕ := if r % 12 = 5 ∨ r % 12 = 7 then 3 else 0
def e9a (r : ℕ) : ℕ := 2 * dl9 r % 6
def e9b (r : ℕ) : ℕ := 4 * dl9 r % 6
def e36a (r : ℕ) : ℕ := (e4 r + e9a r) % 6
def e36b (r : ℕ) : ℕ := (e4 r + e9b r) % 6

theorem dl9_mod {m : ℕ} (h : 9 ∣ m) (n : ℕ) : dl9 (n % m) = dl9 n := by
  simp only [dl9, Nat.mod_mod_of_dvd n h]

theorem e3_mod (n : ℕ) : e3 (n % 3) = e3 n := by simp [e3]
theorem e4_mod {m : ℕ} (h : 4 ∣ m) (n : ℕ) : e4 (n % m) = e4 n := by
  simp only [e4, Nat.mod_mod_of_dvd n h]
theorem e12_mod (n : ℕ) : e12 (n % 12) = e12 n := by simp [e12]
theorem e9a_mod (n : ℕ) : e9a (n % 9) = e9a n := by simp only [e9a, dl9_mod (dvd_refl 9)]
theorem e9b_mod (n : ℕ) : e9b (n % 9) = e9b n := by simp only [e9b, dl9_mod (dvd_refl 9)]
theorem e36a_mod (n : ℕ) : e36a (n % 36) = e36a n := by
  simp only [e36a, e9a, e4_mod (by norm_num : 4 ∣ 36), dl9_mod (by norm_num : 9 ∣ 36)]
theorem e36b_mod (n : ℕ) : e36b (n % 36) = e36b n := by
  simp only [e36b, e9b, e4_mod (by norm_num : 4 ∣ 36), dl9_mod (by norm_num : 9 ∣ 36)]

/-! ### The characters -/

/-- `χ₋₃`. -/
def χ3 : DirichletCharacter ℂ 3 := mkChar 3 e3 (by decide) (by decide)
/-- `χ₋₄`. -/
def χ4 : DirichletCharacter ℂ 4 := mkChar 4 e4 (by decide) (by decide)
/-- `χ₁₂ = (12/·)`. -/
def χ12 : DirichletCharacter ℂ 12 := mkChar 12 e12 (by decide) (by decide +kernel)
/-- `ψ`, cubic modulo `9`, `ψ(2) = ω`. -/
def ψa : DirichletCharacter ℂ 9 := mkChar 9 e9a (by decide) (by decide +kernel)
/-- `ψ̄`. -/
def ψb : DirichletCharacter ℂ 9 := mkChar 9 e9b (by decide) (by decide +kernel)
/-- `κ = χ₋₄ψ`. -/
def κa : DirichletCharacter ℂ 36 := mkChar 36 e36a (by decide) (by decide +kernel)
/-- `κ̄ = χ₋₄ψ̄`. -/
def κb : DirichletCharacter ℂ 36 := mkChar 36 e36b (by decide) (by decide +kernel)

theorem χ3_natCast (n : ℕ) : χ3 n = toC (chT 3 e3 n) := mkChar_natCast _ _ _ _ e3_mod n
theorem χ4_natCast (n : ℕ) : χ4 n = toC (chT 4 e4 n) := mkChar_natCast _ _ _ _ (e4_mod dvd_rfl) n
theorem χ12_natCast (n : ℕ) : χ12 n = toC (chT 12 e12 n) := mkChar_natCast _ _ _ _ e12_mod n
theorem ψa_natCast (n : ℕ) : ψa n = toC (chT 9 e9a n) := mkChar_natCast _ _ _ _ e9a_mod n
theorem ψb_natCast (n : ℕ) : ψb n = toC (chT 9 e9b n) := mkChar_natCast _ _ _ _ e9b_mod n
theorem κa_natCast (n : ℕ) : κa n = toC (chT 36 e36a n) := mkChar_natCast _ _ _ _ e36a_mod n
theorem κb_natCast (n : ℕ) : κb n = toC (chT 36 e36b n) := mkChar_natCast _ _ _ _ e36b_mod n

theorem one_natCast (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = toC (1, 0) := by
  rw [MulChar.one_apply (isUnit_of_subsingleton _), toC_one_zero]

/-! ### Primitivity -/

open DirichletCharacter Paper60.Row40Hecke.Minus

/-- A character value at a unit, through its table. -/
theorem val_unit {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (t : ℕ → ℤ × ℤ)
    (ht : ∀ n : ℕ, χ n = toC (t n)) (r : ℕ) (hr : Nat.Coprime r m) (k : ℕ) (hk : t r = zpW k)
    (hk6 : k % 6 ≠ 0) : χ (ZMod.unitOfCoprime r hr) ≠ 1 := by
  rw [ZMod.coe_unitOfCoprime, ht, hk]
  exact toC_zpW_ne_one hk6

theorem χ3_isPrimitive : χ3.IsPrimitive := by
  refine isPrimitive_of_ne_one_of_prime Nat.prime_three fun h ↦ ?_
  have h2 := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ ((2 : ℕ) : ZMod 3)) h
  simp only [χ3_natCast, MulChar.one_apply (show IsUnit ((2 : ℕ) : ZMod 3) by decide)] at h2
  exact toC_zpW_ne_one (k := 3) (by decide) (by rw [← h2]; rfl)

theorem χ4_isPrimitive : χ4.IsPrimitive := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h2 : ¬ χ4.FactorsThrough 2 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 3 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ χ4_natCast 3 _ 3 (by decide) (by decide))
  intro d hd hf
  have hd' : d ∣ 2 := by
    have key : ∀ x ∈ Nat.properDivisors 4, x ∣ 2 := by decide
    exact key d hd
  exact h2 (FactorsThrough.mono _ hf hd' (by norm_num))

theorem ψa_isPrimitive : ψa.IsPrimitive := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h3 : ¬ ψa.FactorsThrough 3 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 4 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ ψa_natCast 4 _ 4 (by decide) (by decide))
  intro d hd hf
  have hd' : d ∣ 3 := by
    have key : ∀ x ∈ Nat.properDivisors 9, x ∣ 3 := by decide
    exact key d hd
  exact h3 (FactorsThrough.mono _ hf hd' (by norm_num))

theorem ψb_isPrimitive : ψb.IsPrimitive := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h3 : ¬ ψb.FactorsThrough 3 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 4 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ ψb_natCast 4 _ 2 (by decide) (by decide))
  intro d hd hf
  have hd' : d ∣ 3 := by
    have key : ∀ x ∈ Nat.properDivisors 9, x ∣ 3 := by decide
    exact key d hd
  exact h3 (FactorsThrough.mono _ hf hd' (by norm_num))

theorem χ12_isPrimitive : χ12.IsPrimitive := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h4 : ¬ χ12.FactorsThrough 4 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 5 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ χ12_natCast 5 _ 3 (by decide) (by decide))
  have h6 : ¬ χ12.FactorsThrough 6 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 7 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ χ12_natCast 7 _ 3 (by decide) (by decide))
  intro d hd hf
  have hd' : d ∣ 4 ∨ d ∣ 6 := by
    have key : ∀ x ∈ Nat.properDivisors 12, x ∣ 4 ∨ x ∣ 6 := by decide
    exact key d hd
  rcases hd' with h | h
  · exact h4 (FactorsThrough.mono _ hf h (by norm_num))
  · exact h6 (FactorsThrough.mono _ hf h (by norm_num))

theorem κa_isPrimitive : κa.IsPrimitive := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h12 : ¬ κa.FactorsThrough 12 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 13 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ κa_natCast 13 _ 4 (by decide) (by decide))
  have h18 : ¬ κa.FactorsThrough 18 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 19 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ κa_natCast 19 _ 3 (by decide) (by decide))
  intro d hd hf
  have hd' : d ∣ 12 ∨ d ∣ 18 := by
    have key : ∀ x ∈ Nat.properDivisors 36, x ∣ 12 ∨ x ∣ 18 := by decide
    exact key d hd
  rcases hd' with h | h
  · exact h12 (FactorsThrough.mono _ hf h (by norm_num))
  · exact h18 (FactorsThrough.mono _ hf h (by norm_num))

theorem κb_isPrimitive : κb.IsPrimitive := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h12 : ¬ κb.FactorsThrough 12 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 13 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ κb_natCast 13 _ 2 (by decide) (by decide))
  have h18 : ¬ κb.FactorsThrough 18 :=
    not_factorsThrough_of_unit _ (by norm_num) (ZMod.unitOfCoprime 19 (by norm_num))
      (Units.ext (by decide)) (val_unit _ _ κb_natCast 19 _ 3 (by decide) (by decide))
  intro d hd hf
  have hd' : d ∣ 12 ∨ d ∣ 18 := by
    have key : ∀ x ∈ Nat.properDivisors 36, x ∣ 12 ∨ x ∣ 18 := by decide
    exact key d hd
  rcases hd' with h | h
  · exact h12 (FactorsThrough.mono _ hf h (by norm_num))
  · exact h18 (FactorsThrough.mono _ hf h (by norm_num))

/-! ### Values at `-1` -/

theorem neg_one_eq (m : ℕ) [NeZero m] (hm : 1 ≤ m) : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
  rw [Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem χ3_neg_one : χ3 (-1) = -1 := by
  rw [neg_one_eq 3 (by norm_num), χ3_natCast, show chT 3 e3 (3 - 1) = (-1, 0) by decide, toC_neg_one]
theorem χ4_neg_one : χ4 (-1) = -1 := by
  rw [neg_one_eq 4 (by norm_num), χ4_natCast, show chT 4 e4 (4 - 1) = (-1, 0) by decide, toC_neg_one]
theorem χ12_neg_one : χ12 (-1) = 1 := by
  rw [neg_one_eq 12 (by norm_num), χ12_natCast, show chT 12 e12 (12 - 1) = (1, 0) by decide,
    toC_one_zero]
theorem ψa_neg_one : ψa (-1) = 1 := by
  rw [neg_one_eq 9 (by norm_num), ψa_natCast, show chT 9 e9a (9 - 1) = (1, 0) by decide,
    toC_one_zero]
theorem ψb_neg_one : ψb (-1) = 1 := by
  rw [neg_one_eq 9 (by norm_num), ψb_natCast, show chT 9 e9b (9 - 1) = (1, 0) by decide,
    toC_one_zero]
theorem κa_neg_one : κa (-1) = -1 := by
  rw [neg_one_eq 36 (by norm_num), κa_natCast, show chT 36 e36a (36 - 1) = (-1, 0) by decide,
    toC_neg_one]
theorem κb_neg_one : κb (-1) = -1 := by
  rw [neg_one_eq 36 (by norm_num), κb_natCast, show chT 36 e36b (36 - 1) = (-1, 0) by decide,
    toC_neg_one]

theorem one_neg_one : (1 : DirichletCharacter ℂ 1) (-1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

/-! ### The five weight-one series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 36).map (mapGL ℝ)

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 36

/-- `c·E₁^{α,β}` on `Γ₁(36)`, at the natural level `u v = 36`. -/
def ser {u v : ℕ} (c : ℂ) (α : DirichletCharacter ℂ u) (β : DirichletCharacter ℂ v)
    (huv : u * v ∣ 36) : ModularForm G1 1 :=
  c • normalizedCharE1MF (N := 36) α β huv

/-- `A₁ = 72·E₁^{1,κ}`. -/
def A1 : ModularForm G1 1 := ser ((72 : ℕ) : ℂ) (1 : DirichletCharacter ℂ 1) κa (by norm_num)
/-- `A₂ = 72·E₁^{1,κ̄}`. -/
def A2 : ModularForm G1 1 := ser ((72 : ℕ) : ℂ) (1 : DirichletCharacter ℂ 1) κb (by norm_num)
/-- `B = E₁^{χ₋₃,χ₁₂}`. -/
def Bs : ModularForm G1 1 := ser ((1 : ℕ) : ℂ) χ3 χ12 (by norm_num)
/-- `C₁ = E₁^{χ₋₄,ψ}`. -/
def C1 : ModularForm G1 1 := ser ((1 : ℕ) : ℂ) χ4 ψa (by norm_num)
/-- `C₂ = E₁^{χ₋₄,ψ̄}`. -/
def C2 : ModularForm G1 1 := ser ((1 : ℕ) : ℂ) χ4 ψb (by norm_num)

/-- The five series. -/
def S : Fin 5 → ModularForm G1 1 := ![A1, A2, Bs, C1, C2]

/-- The coefficient table of `c·E₁^{α,β}` with constant coefficient `c₀₀`. -/
def tabG (c : ℕ) (c00 : ℤ × ℤ) (αt βt : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  if n = 0 then c00 else c • ∑ d ∈ n.divisors, wmul (αt (n / d)) (βt d)

/-- `72·(−B_{1,κ}/2) = −Σ_{a<36} a κ(a)`. -/
def c0a : ℤ × ℤ := -∑ a ∈ Finset.range 36, a • chT 36 e36a a
/-- `72·(−B_{1,κ̄}/2)`. -/
def c0b : ℤ × ℤ := -∑ a ∈ Finset.range 36, a • chT 36 e36b a

/-- The coefficient tables of the five series. -/
def tabE : Fin 5 → ℕ → ℤ × ℤ :=
  ![tabG 72 c0a (fun _ ↦ (1, 0)) (chT 36 e36a), tabG 72 c0b (fun _ ↦ (1, 0)) (chT 36 e36b),
    tabG 1 0 (chT 3 e3) (chT 12 e12), tabG 1 0 (chT 4 e4) (chT 9 e9a),
    tabG 1 0 (chT 4 e4) (chT 9 e9b)]

/-! ### Coefficients -/

theorem coeff_gen {u v : ℕ} [NeZero u] [NeZero v] (α : DirichletCharacter ℂ u)
    (β : DirichletCharacter ℂ v) (huv : u * v ∣ 36) (c : ℕ) (c00 : ℤ × ℤ) (αt βt : ℕ → ℤ × ℤ)
    (hα : ∀ n : ℕ, α n = toC (αt n)) (hβ : ∀ n : ℕ, β n = toC (βt n))
    (hpar : α (-1) * β (-1) = -1) (hβp : β.IsPrimitive)
    (h0 : (qExpansion 1 (ser (c : ℂ) α β huv)).coeff 0 = toC c00) (n : ℕ) :
    (qExpansion 1 (ser (c : ℂ) α β huv)).coeff n = toC (tabG c c00 αt βt n) := by
  rw [tabG]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, h0]
  rw [ite_eq_right hn, ser, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G1,
    PowerSeries.coeff_smul, smul_eq_mul, qExpansion_normalizedCharE1MF_coeff _ _ _ hpar hβp hn,
    DirichletCharacter.twistedDivisorSum_apply, map_nsmul, nsmul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [toC_wmul, hα, hβ, pow_zero, mul_one]

theorem coeff_zero_of_ne {u v : ℕ} [NeZero u] [NeZero v] (α : DirichletCharacter ℂ u)
    (β : DirichletCharacter ℂ v) (huv : u * v ∣ 36) (c : ℂ) (hu : u ≠ 1) (hv : v ≠ 1)
    (hpar : α (-1) * β (-1) = -1) (hβp : β.IsPrimitive) :
    (qExpansion 1 (ser c α β huv)).coeff 0 = toC 0 := by
  rw [ser, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G1, PowerSeries.coeff_smul,
    smul_eq_mul, qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar hβp, map_zero]
  simp [hu, hv]

theorem coeff_zero_A (β : DirichletCharacter ℂ 36) (βt : ℕ → ℤ × ℤ)
    (hβ : ∀ n : ℕ, β n = toC (βt n)) (hpar : β (-1) = -1) (hβp : β.IsPrimitive) :
    (qExpansion 1 (ser ((72 : ℕ) : ℂ) (1 : DirichletCharacter ℂ 1) β (by norm_num))).coeff 0 =
      toC (-∑ a ∈ Finset.range 36, a • βt a) := by
  have hpar' : (1 : DirichletCharacter ℂ 1) (-1) * β (-1) = -1 := by
    rw [one_neg_one, hpar, one_mul]
  have hne : β ≠ 1 := by
    intro h
    rw [h, MulChar.one_apply (isUnit_one.neg)] at hpar
    norm_num at hpar
  rw [ser, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G1,
    PowerSeries.coeff_smul, smul_eq_mul, qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar' hβp]
  simp only [show (36 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
  have hB : β.generalizedBernoulli 1 = (∑ a ∈ Finset.range 36, (a : ℂ) * toC (βt a)) / 36 := by
    rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hne, Finset.sum_range,
      Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    have e1 : β a = toC (βt (ZMod.val a)) := by rw [← hβ, ZMod.natCast_zmod_val]
    rw [e1, map_div₀, map_natCast, map_natCast]
    show toC (βt (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((36 : ℕ) : ℂ)) =
      ((ZMod.val a : ℕ) : ℂ) * toC (βt (ZMod.val a)) / 36
    push_cast
    ring
  rw [hB, map_neg, map_sum]
  simp_rw [map_nsmul, nsmul_eq_mul]
  push_cast
  ring

theorem coeff_A1 (n : ℕ) : (qExpansion 1 A1).coeff n = toC (tabE 0 n) :=
  coeff_gen _ _ _ 72 c0a _ _ one_natCast κa_natCast (by rw [one_neg_one, κa_neg_one, one_mul])
    κa_isPrimitive (coeff_zero_A κa _ κa_natCast κa_neg_one κa_isPrimitive) n

theorem coeff_A2 (n : ℕ) : (qExpansion 1 A2).coeff n = toC (tabE 1 n) :=
  coeff_gen _ _ _ 72 c0b _ _ one_natCast κb_natCast (by rw [one_neg_one, κb_neg_one, one_mul])
    κb_isPrimitive (coeff_zero_A κb _ κb_natCast κb_neg_one κb_isPrimitive) n

theorem coeff_Bs (n : ℕ) : (qExpansion 1 Bs).coeff n = toC (tabE 2 n) :=
  coeff_gen _ _ _ 1 0 _ _ χ3_natCast χ12_natCast (by rw [χ3_neg_one, χ12_neg_one]; norm_num)
    χ12_isPrimitive (coeff_zero_of_ne _ _ _ _ (by norm_num) (by norm_num)
      (by rw [χ3_neg_one, χ12_neg_one]; norm_num) χ12_isPrimitive) n

theorem coeff_C1 (n : ℕ) : (qExpansion 1 C1).coeff n = toC (tabE 3 n) :=
  coeff_gen _ _ _ 1 0 _ _ χ4_natCast ψa_natCast (by rw [χ4_neg_one, ψa_neg_one]; norm_num)
    ψa_isPrimitive (coeff_zero_of_ne _ _ _ _ (by norm_num) (by norm_num)
      (by rw [χ4_neg_one, ψa_neg_one]; norm_num) ψa_isPrimitive) n

theorem coeff_C2 (n : ℕ) : (qExpansion 1 C2).coeff n = toC (tabE 4 n) :=
  coeff_gen _ _ _ 1 0 _ _ χ4_natCast ψb_natCast (by rw [χ4_neg_one, ψb_neg_one]; norm_num)
    ψb_isPrimitive (coeff_zero_of_ne _ _ _ _ (by norm_num) (by norm_num)
      (by rw [χ4_neg_one, ψb_neg_one]; norm_num) ψb_isPrimitive) n

theorem coeff_S (k : Fin 5) (n : ℕ) : (qExpansion 1 (S k)).coeff n = toC (tabE k n) := by
  fin_cases k
  · exact coeff_A1 n
  · exact coeff_A2 n
  · exact coeff_Bs n
  · exact coeff_C1 n
  · exact coeff_C2 n

/-! ### Transformation under `Γ₀(36)` -/

/-- The lower-right entry of `γ`, modulo `36`. -/
def dd (γ : SL(2, ℤ)) : ZMod 36 := ((γ 1 1 : ℤ) : ZMod 36)

theorem cast_dd {u : ℕ} (hu : u ∣ 36) (γ : SL(2, ℤ)) :
    ((γ 1 1 : ℤ) : ZMod u) = (((dd γ).val : ℕ) : ZMod u) := by
  rw [dd, ← ZMod.cast_intCast hu (γ 1 1), ZMod.cast_eq_val]

theorem slash_ser {u v : ℕ} [NeZero u] [NeZero v] (c : ℂ) (α : DirichletCharacter ℂ u)
    (β : DirichletCharacter ℂ v) (huv : u * v ∣ 36) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑(ser c α β huv) ∣[(1 : ℤ)] mapGL ℝ γ =
      (α (((dd γ).val : ℕ) : ZMod u) * β (((dd γ).val : ℕ) : ZMod v)) • ⇑(ser c α β huv) := by
  have hu : u ∣ 36 := dvd_of_mul_right_dvd huv
  have hv : v ∣ 36 := dvd_of_mul_left_dvd huv
  let g : Gamma0 36 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem c
    (normalizedCharE1MF_mem_modFormCharSpace (N := 36) α β huv)
  have h1 := coe_diamondOp 1 ((Gamma0Map 36).toHomUnits g) g rfl (ser c α β huv)
  change ⇑(ser c α β huv) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, ser, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hd : (((Gamma0Map 36).toHomUnits g : (ZMod 36)ˣ) : ZMod 36) = ((γ 1 1 : ℤ) : ZMod 36) :=
    rfl
  rw [hd, ZMod.cast_intCast hu, ZMod.cast_intCast hv, cast_dd hu, cast_dd hv]

/-- The tables of the first characters. -/
def αT : Fin 5 → ℕ → ℤ × ℤ := ![fun _ ↦ (1, 0), fun _ ↦ (1, 0), chT 3 e3, chT 4 e4, chT 4 e4]

/-- The tables of the second characters. -/
def βT : Fin 5 → ℕ → ℤ × ℤ := ![chT 36 e36a, chT 36 e36b, chT 12 e12, chT 9 e9a, chT 9 e9b]

/-- The character of `S k` at `d`, in `ℤ[ω]`. -/
def charT (k : Fin 5) (d : ℕ) : ℤ × ℤ := wmul (αT k d) (βT k d)

theorem slash_A1 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑A1 ∣[(1 : ℤ)] mapGL ℝ γ = (toC (1, 0) * toC (chT 36 e36a (dd γ).val)) • ⇑A1 := by
  rw [← one_natCast (dd γ).val, ← κa_natCast]; exact slash_ser _ _ _ _ γ hγ

theorem slash_A2 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑A2 ∣[(1 : ℤ)] mapGL ℝ γ = (toC (1, 0) * toC (chT 36 e36b (dd γ).val)) • ⇑A2 := by
  rw [← one_natCast (dd γ).val, ← κb_natCast]; exact slash_ser _ _ _ _ γ hγ

theorem slash_Bs (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑Bs ∣[(1 : ℤ)] mapGL ℝ γ =
      (toC (chT 3 e3 (dd γ).val) * toC (chT 12 e12 (dd γ).val)) • ⇑Bs := by
  rw [← χ3_natCast, ← χ12_natCast]; exact slash_ser _ _ _ _ γ hγ

theorem slash_C1 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑C1 ∣[(1 : ℤ)] mapGL ℝ γ =
      (toC (chT 4 e4 (dd γ).val) * toC (chT 9 e9a (dd γ).val)) • ⇑C1 := by
  rw [← χ4_natCast, ← ψa_natCast]; exact slash_ser _ _ _ _ γ hγ

theorem slash_C2 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑C2 ∣[(1 : ℤ)] mapGL ℝ γ =
      (toC (chT 4 e4 (dd γ).val) * toC (chT 9 e9b (dd γ).val)) • ⇑C2 := by
  rw [← χ4_natCast, ← ψb_natCast]; exact slash_ser _ _ _ _ γ hγ

theorem slash_S (k : Fin 5) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 36) :
    ⇑(S k) ∣[(1 : ℤ)] mapGL ℝ γ = toC (charT k (dd γ).val) • ⇑(S k) := by
  rw [charT, toC_wmul]
  fin_cases k
  · exact slash_A1 γ hγ
  · exact slash_A2 γ hγ
  · exact slash_Bs γ hγ
  · exact slash_C1 γ hγ
  · exact slash_C2 γ hγ

/-! ### Constant terms at the cusps -/

/-- A residue divisible by a prime factor of the modulus is not a unit. -/
theorem nonunit {m p : ℕ} (hp : p ∣ m) (hp1 : p ≠ 1) {x : ℤ} (hx : (p : ℤ) ∣ x) :
    ¬ IsUnit ((x : ℤ) : ZMod m) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  intro hu
  have := hu.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hp) hx
  rw [Int.isUnit_iff] at this
  omega

/-- The constant term of `A₁, A₂` vanishes at `a/c` if `c` is not prime to `36` and `36 ∤ c`. -/
def vA (c : ℤ) : Prop := (2 ∣ c ∨ 3 ∣ c) ∧ ¬ 36 ∣ c

/-- The constant term of `B` vanishes at `a/c` if `12 ∤ c` or `36 ∣ c`, and `3 ∤ c` or
`6 ∣ c` or `9 ∣ c`. -/
def vB (c : ℤ) : Prop := (¬ 12 ∣ c ∨ 36 ∣ c) ∧ (¬ 3 ∣ c ∨ 6 ∣ c ∨ 9 ∣ c)

/-- The constant term of `C₁, C₂` vanishes at `a/c` if `9 ∤ c` or `18 ∣ c`, and `4 ∤ c` or
`12 ∣ c`. -/
def vC (c : ℤ) : Prop := (¬ 9 ∣ c ∨ 18 ∣ c) ∧ (¬ 4 ∣ c ∨ 12 ∣ c)

theorem ct_A (β : DirichletCharacter ℂ 36) (hβ : β.IsPrimitive) (γ : SL(2, ℤ))
    (h : vA (γ 1 0)) :
    constantTermAt γ (ser ((72 : ℕ) : ℂ) (1 : DirichletCharacter ℂ 1) β (by norm_num)) = 0 := by
  rw [ser, map_smul, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ DirichletCharacter.isPrimitive_one_level_one hβ γ]
  have h1 : ¬ ((36 : ℕ) : ℤ) ∣ γ 1 0 := by exact_mod_cast h.2
  have h2 : β ((γ 1 0 / ((1 : ℕ) : ℤ) : ℤ) : ZMod 36) = 0 := by
    apply MulChar.map_nonunit
    rw [Nat.cast_one, Int.ediv_one]
    rcases h.1 with h2 | h3
    · exact nonunit (p := 2) (by norm_num) (by norm_num) (by exact_mod_cast h2)
    · exact nonunit (p := 3) (by norm_num) (by norm_num) (by exact_mod_cast h3)
  rw [ite_eq_right h1, h2]
  simp

theorem ct_Bs (γ : SL(2, ℤ)) (h : vB (γ 1 0)) : constantTermAt γ Bs = 0 := by
  rw [Bs, ser, map_smul, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ χ3_isPrimitive χ12_isPrimitive γ]
  have e1 : (if ((12 : ℕ) : ℤ) ∣ γ 1 0 then χ3 ((-(γ 1 0 / ((12 : ℕ) : ℤ)) : ℤ) : ZMod 3) *
      χ12⁻¹ (γ 0 0 : ZMod 12) else 0) = 0 := by
    split_ifs with H
    · have H' : (12 : ℤ) ∣ γ 1 0 := by exact_mod_cast H
      have h36 : (36 : ℤ) ∣ γ 1 0 := by have := h.1; tauto
      rw [MulChar.map_nonunit _ (nonunit (p := 3) (by norm_num) (by norm_num) (by push_cast; omega)),
        zero_mul]
    · rfl
  have e2 : (if ((3 : ℕ) : ℤ) ∣ γ 1 0 then χ12 ((γ 1 0 / ((3 : ℕ) : ℤ) : ℤ) : ZMod 12) *
      χ3⁻¹ (γ 0 0 : ZMod 3) else 0) = 0 := by
    split_ifs with H
    · have H' : (3 : ℤ) ∣ γ 1 0 := by exact_mod_cast H
      have h69 : (6 : ℤ) ∣ γ 1 0 ∨ (9 : ℤ) ∣ γ 1 0 := by have := h.2; tauto
      rcases h69 with h6 | h9
      · rw [MulChar.map_nonunit _ (nonunit (p := 2) (by norm_num) (by norm_num)
          (by push_cast; omega)), zero_mul]
      · rw [MulChar.map_nonunit _ (nonunit (p := 3) (by norm_num) (by norm_num)
          (by push_cast; omega)), zero_mul]
    · rfl
  rw [e1, e2]
  simp

theorem ct_C (φ : DirichletCharacter ℂ 9) (hφ : φ.IsPrimitive) (γ : SL(2, ℤ))
    (h : vC (γ 1 0)) : constantTermAt γ (ser ((1 : ℕ) : ℂ) χ4 φ (by norm_num)) = 0 := by
  rw [ser, map_smul, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ χ4_isPrimitive hφ γ]
  have e1 : (if ((9 : ℕ) : ℤ) ∣ γ 1 0 then χ4 ((-(γ 1 0 / ((9 : ℕ) : ℤ)) : ℤ) : ZMod 4) *
      φ⁻¹ (γ 0 0 : ZMod 9) else 0) = 0 := by
    split_ifs with H
    · have H' : (9 : ℤ) ∣ γ 1 0 := by exact_mod_cast H
      have h18 : (18 : ℤ) ∣ γ 1 0 := by have := h.1; tauto
      rw [MulChar.map_nonunit _ (nonunit (p := 2) (by norm_num) (by norm_num) (by push_cast; omega)),
        zero_mul]
    · rfl
  have e2 : (if ((4 : ℕ) : ℤ) ∣ γ 1 0 then φ ((γ 1 0 / ((4 : ℕ) : ℤ) : ℤ) : ZMod 9) *
      χ4⁻¹ (γ 0 0 : ZMod 4) else 0) = 0 := by
    split_ifs with H
    · have H' : (4 : ℤ) ∣ γ 1 0 := by exact_mod_cast H
      have h12 : (12 : ℤ) ∣ γ 1 0 := by have := h.2; tauto
      rw [MulChar.map_nonunit _ (nonunit (p := 3) (by norm_num) (by norm_num) (by push_cast; omega)),
        zero_mul]
    · rfl
  rw [e1, e2]
  simp

/-- The cusp conditions of the five series. -/
def vanS : Fin 5 → ℤ → Prop := ![vA, vA, vB, vC, vC]

theorem ct_S (k : Fin 5) (γ : SL(2, ℤ)) (h : vanS k (γ 1 0)) : constantTermAt γ (S k) = 0 := by
  fin_cases k
  · exact ct_A κa κa_isPrimitive γ h
  · exact ct_A κb κb_isPrimitive γ h
  · exact ct_Bs γ h
  · exact ct_C ψa ψa_isPrimitive γ h
  · exact ct_C ψb ψb_isPrimitive γ h

end

end Paper60.OpusBases.T1R12

#print axioms Paper60.OpusBases.T1R12.coeff_S
#print axioms Paper60.OpusBases.T1R12.slash_S
#print axioms Paper60.OpusBases.T1R12.ct_S
