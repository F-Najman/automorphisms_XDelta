import Paper60.OpusFour.Ramified26
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # Weight-one Eisenstein series of level `26` with a quartic character mod `13`

`φ` is the Dirichlet character mod `13` with `φ(2) = i` (`2` is a primitive root mod `13`), so
`φ(2ᵏ) = iᵏ` and `φ(−1) = φ(2⁶) = −1`. For `j ∈ {1, 3}` and `t ∈ {1, 2}`,
`E j t = 26 · E₁^{1, φʲ}(t τ)` is a weight-one form on `Γ₁(26)` whose `q`-expansion has
coefficients in `ℤ[i]`; we record them exactly as pairs `(a, b) ↦ a + b i` (`tabE`).

`Δ = {1, 3, 9, 17, 23, 25}` (Table 1, row 4) consists of the residues that are squares mod `13`, so
`φʲ(d) = ±1` for `d ∈ Δ`: `E j t|γ = sgn γ · E j t` for `γ ∈ Γ_Δ(26)` (`slash_E`), with
`sgn γ = 1` if `d ≡ 1, 3, 9 (mod 13)` and `−1` if `d ≡ 4, 10, 12`. -/

namespace Paper60.OpusBases.T1R4

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open scoped MatrixGroups ModularForm

noncomputable section

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-! ### `ℤ[i]` as pairs of integers -/

/-- `(a, b) ↦ a + b i`. -/
def toCi : ℤ × ℤ →+ ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * I
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

theorem toCi_apply (p : ℤ × ℤ) : toCi p = (p.1 : ℂ) + (p.2 : ℂ) * I := rfl

/-- Multiplication in `ℤ[i]`. -/
def imul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem toCi_imul (x y : ℤ × ℤ) : toCi (imul x y) = toCi x * toCi y := by
  simp only [toCi_apply, imul]
  push_cast
  linear_combination (-(x.2 : ℂ) * y.2) * I_sq

theorem toCi_int (a : ℤ) : toCi (a, 0) = a := by simp [toCi_apply]

/-- `iᵐ` in `ℤ[i]`. -/
def ipow (m : ℕ) : ℤ × ℤ :=
  (![(1, 0), (0, 1), (-1, 0), (0, -1)] : Fin 4 → ℤ × ℤ) ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩

theorem I_pow_mod (m : ℕ) : I ^ m = I ^ (m % 4) := by
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [pow_add, pow_mul, I_pow_four, one_pow, mul_one]

theorem I_pow_eq (m : ℕ) : I ^ m = toCi (ipow m) := by
  rw [I_pow_mod]
  have h : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hz : ipow m = ipow (m % 4) := by simp [ipow]
  rw [hz]
  generalize m % 4 = r at h ⊢
  interval_cases r
  · simp [ipow, toCi_apply]
  · simp [ipow, toCi_apply]
  · rw [I_sq]; simp [ipow, toCi_apply]
  · rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; simp [ipow, toCi_apply]

/-! ### The quartic character -/

/-- Discrete logarithm to base `2` modulo `13`. -/
def dl (r : ℕ) : ℕ :=
  (![0, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6] : Fin 13 → ℕ) ⟨r % 13, Nat.mod_lt _ (by norm_num)⟩

def Iu : ℂˣ := Units.mk0 I I_ne_zero

def phiHom : (ZMod 13)ˣ →* ℂˣ where
  toFun u := Iu ^ dl (u : ZMod 13).val
  map_one' := by
    have : dl ((1 : (ZMod 13)ˣ) : ZMod 13).val = 0 := by decide
    rw [this, pow_zero]
  map_mul' u v := by
    have key : ∀ u v : (ZMod 13)ˣ, dl ((u * v : (ZMod 13)ˣ) : ZMod 13).val % 4 =
        (dl (u : ZMod 13).val + dl (v : ZMod 13).val) % 4 := by decide +kernel
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Iu, Units.val_mk0]
    rw [I_pow_mod, key, ← I_pow_mod]

/-- The quartic character modulo `13`, `φ(2) = i`. -/
def φ : DirichletCharacter ℂ 13 := MulChar.ofUnitHom phiHom

theorem φ_apply (a : ZMod 13) : φ a = if a = 0 then 0 else I ^ dl a.val := by
  split_ifs with ha
  · rw [ha]; exact MulChar.map_zero φ
  · obtain ⟨u, rfl⟩ := (Ne.isUnit ha)
    rw [φ, MulChar.ofUnitHom_coe]
    simp [phiHom, Iu]

theorem φpow_apply (j : ℕ) (hj : j ≠ 0) (a : ZMod 13) :
    (φ ^ j) a = if a = 0 then 0 else I ^ (j * dl a.val) := by
  rw [MulChar.pow_apply' φ hj, φ_apply]
  split_ifs
  · exact zero_pow hj
  · rw [← pow_mul, mul_comm]

/-- `φʲ(d)` in `ℤ[i]`. -/
def chiI (j d : ℕ) : ℤ × ℤ := if d % 13 = 0 then 0 else ipow (j * dl d)

theorem dl_mod (d : ℕ) : dl d = dl (d % 13) := by simp [dl]

theorem φpow_natCast (j : ℕ) (hj : j ≠ 0) (d : ℕ) : (φ ^ j) (d : ZMod 13) = toCi (chiI j d) := by
  rw [φpow_apply j hj, chiI, ZMod.val_natCast]
  have h0 : ((d : ZMod 13) = 0) ↔ d % 13 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  by_cases hd : d % 13 = 0
  · rw [ite_eq_left (h0.mpr hd), ite_eq_left hd, map_zero]
  · rw [ite_eq_right (fun h => hd (h0.mp h)), ite_eq_right hd, I_pow_eq, dl_mod d]

theorem I_pow_odd (j : ℕ) (hj : j % 2 = 1) (c : ℕ) (hc : c % 4 = 2) : I ^ (j * c) = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = 4 * k + 2 := ⟨c / 4, by omega⟩
  have e : (2 * m + 1) * (4 * k + 2) = 4 * ((2 * m + 1) * k + m) + 2 := by ring
  rw [e, pow_add, pow_mul, I_pow_four, one_pow, one_mul, I_sq]

theorem I_pow_four_dvd (j c : ℕ) (hc : c % 4 = 0) : I ^ (j * c) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, c = 4 * k := ⟨c / 4, by omega⟩
  rw [show j * (4 * k) = 4 * (j * k) by ring, pow_mul, I_pow_four, one_pow]

theorem φpow_neg_one (j : ℕ) (hj : j % 2 = 1) : (φ ^ j) (-1) = -1 := by
  have h12 : (-1 : ZMod 13) = ((12 : ℕ) : ZMod 13) := by decide
  rw [h12, φpow_apply j (by omega), ite_eq_right (by decide)]
  exact I_pow_odd j hj _ (by decide)

theorem φpow_ne_one (j : ℕ) (hj : j % 4 ≠ 0) : φ ^ j ≠ 1 := by
  intro h
  have h2 : (φ ^ j) ((2 : ℕ) : ZMod 13) = (1 : DirichletCharacter ℂ 13) ((2 : ℕ) : ZMod 13) := by
    rw [h]
  rw [φpow_natCast j (by omega), MulChar.one_apply (by decide)] at h2
  have hz : chiI j 2 = ipow j := by simp [chiI, dl]
  rw [hz] at h2
  have h4 : ipow j ≠ (1, 0) := by
    have hr : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have : ipow j = ipow (j % 4) := by simp [ipow]
    rw [this]
    generalize j % 4 = r at hr hj
    interval_cases r <;> simp_all [ipow]
  apply h4
  have hinj : ∀ p : ℤ × ℤ, toCi p = 1 → p = (1, 0) := by
    intro p hp
    rw [toCi_apply] at hp
    have him := congrArg Complex.im hp
    have hre := congrArg Complex.re hp
    simp at him hre
    have hb' : p.2 = 0 := by exact_mod_cast him
    have ha : p.1 = 1 := by exact_mod_cast hre
    exact Prod.ext ha hb'
  exact hinj _ h2

theorem φpow_isPrimitive (j : ℕ) (hj : j % 4 ≠ 0) : (φ ^ j).IsPrimitive :=
  DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num) (φpow_ne_one j hj)

/-! ### The weight-one series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 26).map (mapGL ℝ)

theorem dvd_t (t : ℕ) (ht : t = 1 ∨ t = 2) : t * (1 * 13) ∣ 26 := by
  rcases ht with rfl | rfl <;> decide

/-- `E j t = 26 · E₁^{1, φʲ}(t τ)`. -/
def E (j t : ℕ) (ht : t = 1 ∨ t = 2) : ModularForm G1 1 :=
  (26 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) (φ ^ j) t (dvd_t t ht)

/-- `∑_{d ∣ m} φʲ(d)`. -/
def divI (j m : ℕ) : ℤ × ℤ := ∑ d ∈ m.divisors, chiI j d

/-- `-∑_{a < 13} a φʲ(a) = 26 · (-B_{1,φʲ}/2)`. -/
def c0I (j : ℕ) : ℤ × ℤ := -∑ a ∈ Finset.range 13, a • chiI j a

def tabE (j t n : ℕ) : ℤ × ℤ :=
  if n = 0 then c0I j else if n % t = 0 then (26 : ℕ) • divI j (n / t) else 0

theorem coeff_E (j t : ℕ) (ht : t = 1 ∨ t = 2) (hj : j % 2 = 1) (n : ℕ) :
    (qExpansion 1 (E j t ht)).coeff n = toCi (tabE j t n) := by
  have hj0 : j ≠ 0 := by omega
  have hj4 : j % 4 ≠ 0 := by omega
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (φ ^ j) (-1) = -1 := by
    rw [φpow_neg_one j hj, MulChar.one_apply (isUnit_one.neg)]; ring
  have hprim := φpow_isPrimitive j hj4
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 26), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ hpar hprim, ite_eq_left rfl]
    simp only [show (13 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
    have hB : (φ ^ j).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 13, (a : ℂ) * toCi (chiI j a)) / 13 := by
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (φpow_ne_one j hj4),
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (φ ^ j) a = toCi (chiI j (ZMod.val a)) := by
        rw [← φpow_natCast j hj0, ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toCi (chiI j (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((13 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toCi (chiI j (ZMod.val a)) / 13
      push_cast
      ring
    rw [hB, c0I, map_neg, map_sum]
    simp_rw [map_nsmul, nsmul_eq_mul]
    ring
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ hpar hprim hn, ite_eq_right hn]
    by_cases hdvd : t ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left (Nat.mod_eq_zero_of_dvd hdvd),
        DirichletCharacter.twistedDivisorSum_apply, map_nsmul, nsmul_eq_mul, divI, map_sum,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
        pow_zero, mul_one, φpow_natCast j hj0]
      push_cast
      ring
    · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd (Nat.dvd_of_mod_eq_zero h)), map_zero,
        mul_zero]

/-! ### Transformation under `Γ_Δ(26)` -/

/-- The residues mod `13` of `Δ` with `φ = 1`. -/
def P13 : Finset (ZMod 13) := {1, 3, 9}

/-- The sign `φ(d) = ±1` of `γ ∈ Γ_Δ(26)`. -/
def sgn (γ : SL(2, ℤ)) : ℂ := if ((γ 1 1 : ℤ) : ZMod 13) ∈ P13 then 1 else -1

theorem sgn_sq (γ : SL(2, ℤ)) : sgn γ ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem slash_E (j t : ℕ) (ht : t = 1 ∨ t = 2) (hj : j % 2 = 1) (γ : SL(2, ℤ))
    (hγ : γ ∈ OpusFour.Ramified26.H) :
    ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • ⇑(E j t ht) := by
  have hγ0 : γ ∈ Gamma0 26 := OpusFour.Ramified26.H_le hγ
  let g : Gamma0 26 := ⟨γ, hγ0⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (26 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) (φ ^ j)
      (dvd_t t ht))
  have h1 := coe_diamondOp 1 ((Gamma0Map 26).toHomUnits g) g rfl (E j t ht)
  change ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 26).toHomUnits g : (ZMod 26)ˣ) : ZMod 26) = ((γ 1 1 : ℤ) : ZMod 26) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 13 ∣ 26)]
  have hS := ((OpusFour.Ramified26.mem_H_iff γ).mp hγ).2
  have key : ∀ x ∈ OpusFour.Ramified26.S,
      (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val = 1 ∨
      (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val = 3 ∨
      (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val = 9 ∨
      (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val = 4 ∨
      (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val = 10 ∨
      (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val = 12 := by decide
  have hcast : ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) ((γ 1 1 : ℤ) : ZMod 26) =
      ((γ 1 1 : ℤ) : ZMod 13) := by simp
  have hv := key _ hS
  rw [hcast] at hv
  set r : ZMod 13 := ((γ 1 1 : ℤ) : ZMod 13) with hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hv
    simp at hv
  unfold sgn
  rw [← hr, φpow_apply j (by omega), ite_eq_right hr0]
  have hmem : r ∈ P13 ↔ r.val = 1 ∨ r.val = 3 ∨ r.val = 9 := by
    have h : ∀ s : ZMod 13, s ∈ P13 ↔ s.val = 1 ∨ s.val = 3 ∨ s.val = 9 := by decide
    exact h r
  rcases hv with h | h | h | h | h | h
  · rw [ite_eq_left (hmem.mpr (Or.inl h)), h]; exact I_pow_four_dvd j _ (by decide)
  · rw [ite_eq_left (hmem.mpr (Or.inr (Or.inl h))), h]; exact I_pow_four_dvd j _ (by decide)
  · rw [ite_eq_left (hmem.mpr (Or.inr (Or.inr h))), h]; exact I_pow_four_dvd j _ (by decide)
  · rw [ite_eq_right (by rw [hmem]; omega), h]; exact I_pow_odd j hj _ (by decide)
  · rw [ite_eq_right (by rw [hmem]; omega), h]; exact I_pow_odd j hj _ (by decide)
  · rw [ite_eq_right (by rw [hmem]; omega), h]; exact I_pow_odd j hj _ (by decide)

end

end Paper60.OpusBases.T1R4

#print axioms Paper60.OpusBases.T1R4.coeff_E
#print axioms Paper60.OpusBases.T1R4.slash_E
