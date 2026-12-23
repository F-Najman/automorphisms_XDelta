import Paper60.OpusFour.Table1Mask
import Paper60.NextCountsWork.L21Eis

/-! # Weight-one Eisenstein series of level `26` with a character mod `13` of order `12`

`ψ` is the Dirichlet character mod `13` with `ψ(2) = ζ = −ωi = e^{2πi/12}` (`2` is a primitive
root mod `13`), so `ψ(2ᵏ) = ζᵏ` and `ψ(−1) = ζ⁶ = −1`. Elements of `ℤ[ζ] = ℤ[ω][i]` are recorded
as pairs of pairs `((a, b), (c, d)) ↦ a + bω + (c + dω)i` (`Z12`, `toC12`), with `ω` and the
arithmetic of `ℤ[ω]` from `Paper60.L21`. For odd `a` and `t ∈ {1, 2}`,
`E a t = 26 · E₁^{1, ψᵃ}(t τ)` is a weight-one form on `Γ₁(26)` with coefficients `tabE a t`.
Under `γ ∈ Γ₀(26)` it is multiplied by `ψᵃ(d)` (`slash_E`). On `Γ_Δ(26)`, `Δ = {1, 5, 21, 25}`
(Table 1, row 5), `ψᵃ(d) ψᵇ(d) = 1` whenever `4 ∣ a + b` (`psi_mul_psi`). -/

namespace Paper60.OpusBases.T1R5

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open Paper60.L21 (ω toC wmul toC_wmul ω_sq toC_apply)
open scoped MatrixGroups ModularForm

noncomputable section

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-! ### `ℤ[ζ] = ℤ[ω][i]` -/

/-- `((a, b), (c, d)) ↦ a + bω + (c + dω)i`. -/
abbrev Z12 := (ℤ × ℤ) × (ℤ × ℤ)

def toC12 (x : Z12) : ℂ := toC x.1 + toC x.2 * I

theorem toC12_add (x y : Z12) : toC12 (x + y) = toC12 x + toC12 y := by
  simp only [toC12, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem toC12_zero : toC12 0 = 0 := by simp [toC12]

theorem toC12_sum {ι : Type*} (s : Finset ι) (f : ι → Z12) :
    toC12 (∑ i ∈ s, f i) = ∑ i ∈ s, toC12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC12_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toC12_add, ih]

theorem toC12_nsmul (n : ℕ) (x : Z12) : toC12 (n • x) = n * toC12 x := by
  unfold toC12
  rw [Prod.smul_fst, Prod.smul_snd, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem toC12_neg (x : Z12) : toC12 (-x) = -toC12 x := by
  simp only [toC12, Prod.fst_neg, Prod.snd_neg, map_neg]
  ring

theorem toC12_int (a : ℤ) : toC12 ((a, 0), 0) = a := by
  simp [toC12, toC_apply]

/-- Multiplication in `ℤ[ω][i]`. -/
def mul12 (x y : Z12) : Z12 := (wmul x.1 y.1 - wmul x.2 y.2, wmul x.1 y.2 + wmul x.2 y.1)

theorem toC12_mul12 (x y : Z12) : toC12 (mul12 x y) = toC12 x * toC12 y := by
  simp only [toC12, mul12, map_sub, map_add, toC_wmul]
  linear_combination (-(toC x.2 * toC y.2)) * I_sq

def one12 : Z12 := ((1, 0), 0)

theorem toC12_one : toC12 one12 = 1 := by simp [toC12, one12, toC_apply]

/-- `ζ = −ωi`. -/
def zeta : Z12 := (0, (0, -1))

/-- `ζ = e^{2πi/12}`. -/
def ζ : ℂ := toC12 zeta

/-- `ζᵏ` in `ℤ[ω][i]`. -/
def zp : ℕ → Z12
  | 0 => one12
  | k + 1 => mul12 zeta (zp k)

theorem ζ_pow_zp (k : ℕ) : ζ ^ k = toC12 (zp k) := by
  induction k with
  | zero => rw [pow_zero, zp, toC12_one]
  | succ k ih => rw [pow_succ, ih, zp, toC12_mul12, mul_comm]; rfl

theorem ζ_pow_twelve : ζ ^ 12 = 1 := by
  rw [ζ_pow_zp, show zp 12 = one12 by decide, toC12_one]

theorem ζ_pow_six : ζ ^ 6 = -1 := by
  rw [ζ_pow_zp, show zp 6 = -one12 by decide, toC12_neg, toC12_one]

theorem ζ_ne_zero : ζ ≠ 0 := by
  intro h
  have := ζ_pow_twelve
  rw [h] at this
  norm_num at this

theorem ζ_pow_mod (m : ℕ) : ζ ^ m = ζ ^ (m % 12) := by
  conv_lhs => rw [← Nat.mod_add_div m 12]
  rw [pow_add, pow_mul, ζ_pow_twelve, one_pow, mul_one]

/-- `ζᵐ` in `ℤ[ω][i]`, through the period `12`. -/
def zpw (m : ℕ) : Z12 := zp (m % 12)

theorem ζ_pow (m : ℕ) : ζ ^ m = toC12 (zpw m) := by
  rw [ζ_pow_mod, ζ_pow_zp]
  rfl

/-! ### The character of order twelve -/

/-- Discrete logarithm to base `2` modulo `13`. -/
def dl (r : ℕ) : ℕ :=
  (![0, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6] : Fin 13 → ℕ) ⟨r % 13, Nat.mod_lt _ (by norm_num)⟩

def ζu : ℂˣ := Units.mk0 ζ ζ_ne_zero

def psiHom : (ZMod 13)ˣ →* ℂˣ where
  toFun u := ζu ^ dl (u : ZMod 13).val
  map_one' := by
    have : dl ((1 : (ZMod 13)ˣ) : ZMod 13).val = 0 := by decide
    rw [this, pow_zero]
  map_mul' u v := by
    have key : ∀ u v : (ZMod 13)ˣ, dl ((u * v : (ZMod 13)ˣ) : ZMod 13).val % 12 =
        (dl (u : ZMod 13).val + dl (v : ZMod 13).val) % 12 := by decide +kernel
    rw [← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0]
    rw [ζ_pow_mod, key, ← ζ_pow_mod]

/-- The character modulo `13` of order `12`, `ψ(2) = ζ`. -/
def ψ : DirichletCharacter ℂ 13 := MulChar.ofUnitHom psiHom

theorem ψ_apply (a : ZMod 13) : ψ a = if a = 0 then 0 else ζ ^ dl a.val := by
  split_ifs with ha
  · rw [ha]; exact MulChar.map_zero ψ
  · obtain ⟨u, rfl⟩ := (Ne.isUnit ha)
    rw [ψ, MulChar.ofUnitHom_coe]
    simp [psiHom, ζu]

theorem ψpow_apply (j : ℕ) (hj : j ≠ 0) (a : ZMod 13) :
    (ψ ^ j) a = if a = 0 then 0 else ζ ^ (j * dl a.val) := by
  rw [MulChar.pow_apply' ψ hj, ψ_apply]
  split_ifs
  · exact zero_pow hj
  · rw [← pow_mul, mul_comm]

/-- `ψʲ(d)` in `ℤ[ω][i]`. -/
def chiZ (j d : ℕ) : Z12 := if d % 13 = 0 then 0 else zpw (j * dl d)

theorem dl_mod (d : ℕ) : dl d = dl (d % 13) := by simp [dl]

theorem ψpow_natCast (j : ℕ) (hj : j ≠ 0) (d : ℕ) : (ψ ^ j) (d : ZMod 13) = toC12 (chiZ j d) := by
  rw [ψpow_apply j hj, chiZ, ZMod.val_natCast]
  have h0 : ((d : ZMod 13) = 0) ↔ d % 13 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  by_cases hd : d % 13 = 0
  · rw [ite_eq_left (h0.mpr hd), ite_eq_left hd, toC12_zero]
  · rw [ite_eq_right (fun h => hd (h0.mp h)), ite_eq_right hd, ζ_pow, dl_mod d]

theorem ψpow_neg_one (j : ℕ) (hj : j % 2 = 1) : (ψ ^ j) (-1) = -1 := by
  have h12 : (-1 : ZMod 13) = ((12 : ℕ) : ZMod 13) := by decide
  rw [h12, ψpow_apply j (by omega), ite_eq_right (by decide)]
  have hdl : dl (((12 : ℕ) : ZMod 13).val) = 6 := by decide
  rw [hdl, mul_comm, pow_mul, ζ_pow_six]
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  rw [pow_succ, pow_mul]
  norm_num

theorem ψpow_ne_one (j : ℕ) (hj : j % 2 = 1) : ψ ^ j ≠ 1 := by
  intro h
  have h1 := ψpow_neg_one j hj
  rw [h, MulChar.one_apply (isUnit_one.neg)] at h1
  norm_num at h1

theorem ψpow_isPrimitive (j : ℕ) (hj : j % 2 = 1) : (ψ ^ j).IsPrimitive :=
  DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num) (ψpow_ne_one j hj)

/-! ### The weight-one series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 26).map (mapGL ℝ)

theorem dvd_t (t : ℕ) (ht : t = 1 ∨ t = 2) : t * (1 * 13) ∣ 26 := by
  rcases ht with rfl | rfl <;> decide

/-- `E a t = 26 · E₁^{1, ψᵃ}(t τ)`. -/
def E (j t : ℕ) (ht : t = 1 ∨ t = 2) : ModularForm G1 1 :=
  (26 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) (ψ ^ j) t (dvd_t t ht)

/-- `∑_{d ∣ m} ψʲ(d)`. -/
def divZ (j m : ℕ) : Z12 := ∑ d ∈ m.divisors, chiZ j d

/-- `-∑_{a < 13} a ψʲ(a) = 26 · (-B_{1,ψʲ}/2)`. -/
def c0Z (j : ℕ) : Z12 := -∑ a ∈ Finset.range 13, a • chiZ j a

def tabE (j t n : ℕ) : Z12 :=
  if n = 0 then c0Z j else if n % t = 0 then (26 : ℕ) • divZ j (n / t) else 0

theorem coeff_E (j t : ℕ) (ht : t = 1 ∨ t = 2) (hj : j % 2 = 1) (n : ℕ) :
    (qExpansion 1 (E j t ht)).coeff n = toC12 (tabE j t n) := by
  have hj0 : j ≠ 0 := by omega
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (ψ ^ j) (-1) = -1 := by
    rw [ψpow_neg_one j hj, MulChar.one_apply (isUnit_one.neg)]; ring
  have hprim := ψpow_isPrimitive j hj
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 26), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ hpar hprim, ite_eq_left rfl]
    simp only [show (13 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
    have hB : (ψ ^ j).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 13, (a : ℂ) * toC12 (chiZ j a)) / 13 := by
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (ψpow_ne_one j hj),
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (ψ ^ j) a = toC12 (chiZ j (ZMod.val a)) := by
        rw [← ψpow_natCast j hj0, ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toC12 (chiZ j (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((13 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toC12 (chiZ j (ZMod.val a)) / 13
      push_cast
      ring
    rw [hB, c0Z, toC12_neg, toC12_sum]
    simp_rw [toC12_nsmul]
    ring
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ hpar hprim hn, ite_eq_right hn]
    by_cases hdvd : t ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left (Nat.mod_eq_zero_of_dvd hdvd),
        DirichletCharacter.twistedDivisorSum_apply, toC12_nsmul, divZ, toC12_sum,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
        pow_zero, mul_one, ψpow_natCast j hj0]
      push_cast
      ring
    · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd (Nat.dvd_of_mod_eq_zero h)),
        toC12_zero, mul_zero]

/-! ### Transformation under `Γ₀(26)` and `Γ_Δ(26)` -/

/-- The lower-right entry of `γ`, modulo `13`. -/
def dd (γ : SL(2, ℤ)) : ZMod 13 := ((γ 1 1 : ℤ) : ZMod 13)

theorem slash_E (j t : ℕ) (ht : t = 1 ∨ t = 2) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26) :
    ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ γ = (ψ ^ j) (dd γ) • ⇑(E j t ht) := by
  let g : Gamma0 26 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (26 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) (ψ ^ j)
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
  rfl

/-- The residues of `Δ = {1, 5, 21, 25}` (Table 1, row 5). -/
def S5 : Finset (ZMod 26) := {1, 5, 21, 25}

theorem mem_H_iff (γ : SL(2, ℤ)) (hγ : γ ∈ OpusFour.Table1Mask.T1Row5.H) :
    γ ∈ Gamma0 26 ∧ ((γ 1 1 : ℤ) : ZMod 26) ∈ S5 := by
  refine ⟨gammaDelta_le_gamma0 26 _ hγ, ?_⟩
  obtain ⟨-, u, hu, he⟩ := mem_gammaDelta_entries_iff.mp hγ
  rw [OpusFour.Table1Mask.T1Row5.Da_eq, IndependentWork.GenusEnumeration.mem_maskSub] at hu
  have key : ∀ x : ZMod 26, (35651618 : ℕ).testBit x.val = true → x ∈ S5 := by decide +kernel
  rw [← he]
  exact key _ hu

/-- `ψᵃ(d) ψᵇ(d) = 1` on `Γ_Δ(26)` when `4 ∣ a + b`: `ψ⁴` is trivial on `Δ`. -/
theorem psi_mul_psi (a b : ℕ) (hab : 4 ∣ a + b) (ha : a ≠ 0) (hb : b ≠ 0) (γ : SL(2, ℤ))
    (hγ : γ ∈ OpusFour.Table1Mask.T1Row5.H) : (ψ ^ a) (dd γ) * (ψ ^ b) (dd γ) = 1 := by
  have hS := (mem_H_iff γ hγ).2
  have key : ∀ x ∈ S5, (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x) ≠ 0 ∧
      dl (ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) x).val % 3 = 0 := by decide
  have hcast : ZMod.castHom (by norm_num : 13 ∣ 26) (ZMod 13) ((γ 1 1 : ℤ) : ZMod 26) = dd γ := by
    simp [dd]
  obtain ⟨h0, h3⟩ := key _ hS
  rw [hcast] at h0 h3
  rw [ψpow_apply a ha, ψpow_apply b hb, ite_eq_right h0, ite_eq_right h0, ← pow_add, ← add_mul]
  obtain ⟨k, hk⟩ := hab
  obtain ⟨m, hm⟩ : ∃ m, dl (dd γ).val = 3 * m :=
    ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)).symm⟩
  rw [hk, hm, show 4 * k * (3 * m) = 12 * (k * m) by ring, pow_mul, ζ_pow_twelve, one_pow]

end

end Paper60.OpusBases.T1R5

#print axioms Paper60.OpusBases.T1R5.coeff_E
#print axioms Paper60.OpusBases.T1R5.slash_E
#print axioms Paper60.OpusBases.T1R5.psi_mul_psi
