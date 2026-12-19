import Paper60.NextCountsWork.L21Eis

/-! # Weight-one Eisenstein series of level `98` with characters mod `7`

`χ = Paper60.L21.χ` is the character mod `7` with `χ(3) = ζ₆ = 1 + ω`, `ω = (−1 + √−3)/2`; its
values lie in `ℤ[ω]`, recorded as pairs `(a, b) ↦ a + bω` (`L21.toC`).

* `E t = 14 · E₁^{1, χ³}(tτ)` (`t ∈ {1, 7}`) is a weight-one form on `Γ₁(98)` with coefficients
  `L21.tabE 3 t` (`coeff_E`). `χ³ = (·/7)` is the odd quadratic character, so `E 1 = 7 + 14q + …` is
  seven times the theta series of `x² + xy + 2y²`.
* `A a b = E₁^{χᵃ, χᵇ}` (`a, b ≢ 0 mod 6`, `a + b` odd) has coefficients `tabA a b n =
  Σ_{d ∣ n} χᵃ(n/d) χᵇ(d)` and constant term `0` (`coeff_A`).
* Under `γ ∈ Γ₀(98)` with lower-right entry `d`, `E t` is multiplied by `χ³(d)` and `A a b` by
  `χᵃ(d)χᵇ(d)` (`slash_E`, `slash_A`). The products `E·E` and `A 1 4 · A 2 5` therefore have
  trivial character (`char_EE`, `char_AB`). -/

namespace Paper60.OpusBases.X98

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open Paper60.L21 (χ toC toC_apply wmul toC_wmul chiW χpow_natCast χpow_isPrimitive χpow_ne_one
  χpow_neg_one tabE c0W divW zpW ζ ζ_pow ζ_cube)
open scoped MatrixGroups ModularForm

noncomputable section

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 98).map (mapGL ℝ)

/-! ### Parity -/

/-- `χʲ(−1) = (−1)ʲ`. -/
theorem χpow_neg_one' (j : ℕ) (hj : j ≠ 0) : (χ ^ j) (-1) = (-1) ^ j := by
  have h6 : (-1 : ZMod 7) = ((6 : ℕ) : ZMod 7) := by decide
  rw [h6, χpow_natCast j hj]
  have : chiW j 6 = zpW (j * 3) := by simp [chiW, Paper60.L21.dlN]
  rw [this, ← ζ_pow, mul_comm, pow_mul, ζ_cube]

/-! ### `E t = 14 · E₁^{1, χ³}(tτ)` -/

theorem dvd_t (t : ℕ) (ht : t = 1 ∨ t = 7) : t * (1 * 7) ∣ 98 := by
  rcases ht with rfl | rfl <;> decide

/-- `E t = 14 · E₁^{1, χ³}(t τ)`. -/
def E (t : ℕ) (ht : t = 1 ∨ t = 7) : ModularForm G1 1 :=
  (14 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) (χ ^ 3) t (dvd_t t ht)

theorem coeff_E (t : ℕ) (ht : t = 1 ∨ t = 7) (n : ℕ) :
    (qExpansion 1 (E t ht)).coeff n = toC (tabE 3 t n) := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (χ ^ 3) (-1) = -1 := by
    rw [χpow_neg_one 3 rfl, MulChar.one_apply (isUnit_one.neg)]; ring
  have hprim := χpow_isPrimitive 3 (by decide)
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 98), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ hpar hprim, ite_eq_left rfl]
    simp only [show (7 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
    have hB : (χ ^ 3).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 7, (a : ℂ) * toC (chiW 3 a)) / 7 := by
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (χpow_ne_one 3 (by decide)),
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (χ ^ 3) a = toC (chiW 3 (ZMod.val a)) := by
        rw [← χpow_natCast 3 (by decide), ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toC (chiW 3 (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((7 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toC (chiW 3 (ZMod.val a)) / 7
      push_cast
      ring
    rw [hB, c0W, map_neg, map_sum]
    simp_rw [map_nsmul, nsmul_eq_mul]
    ring
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ hpar hprim hn, ite_eq_right hn]
    by_cases hdvd : t ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left (Nat.mod_eq_zero_of_dvd hdvd),
        DirichletCharacter.twistedDivisorSum_apply, map_nsmul, nsmul_eq_mul, divW, map_sum,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
        pow_zero, mul_one, χpow_natCast 3 (by decide)]
      push_cast
      ring
    · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd (Nat.dvd_of_mod_eq_zero h)), map_zero, mul_zero]

/-! ### `A a b = E₁^{χᵃ, χᵇ}` -/

/-- `A a b = E₁^{χᵃ, χᵇ}`, a weight-one form on `Γ₁(98)`. -/
def A (a b : ℕ) : ModularForm G1 1 :=
  normalizedCharE1MF (N := 98) (χ ^ a) (χ ^ b) (by norm_num)

/-- `Σ_{d ∣ n} χᵃ(n/d) χᵇ(d)` in `ℤ[ω]` (`0` for `n = 0`). -/
def tabA (a b n : ℕ) : ℤ × ℤ :=
  if n = 0 then 0 else ∑ d ∈ n.divisors, wmul (chiW a (n / d)) (chiW b d)

theorem coeff_A (a b : ℕ) (ha : a % 6 ≠ 0) (hb : b % 6 ≠ 0) (hab : (a + b) % 2 = 1) (n : ℕ) :
    (qExpansion 1 (A a b)).coeff n = toC (tabA a b n) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hpar : (χ ^ a) (-1) * (χ ^ b) (-1) = -1 := by
    rw [χpow_neg_one' a ha0, χpow_neg_one' b hb0, ← pow_add]
    obtain ⟨m, hm⟩ : ∃ m, a + b = 2 * m + 1 := ⟨(a + b) / 2, by omega⟩
    rw [hm, pow_succ, pow_mul]
    norm_num
  have hprim := χpow_isPrimitive b hb
  rw [A, tabA]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar hprim, ite_eq_left rfl, map_zero]
    simp
  · rw [qExpansion_normalizedCharE1MF_coeff _ _ _ hpar hprim hn, ite_eq_right hn,
      DirichletCharacter.twistedDivisorSum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [toC_wmul, ← χpow_natCast a ha0, ← χpow_natCast b hb0]
    ring

/-! ### Transformation under `Γ₀(98)` -/

/-- The lower-right entry of `γ`, modulo `7`. -/
def d7 (γ : SL(2, ℤ)) : ZMod 7 := ((γ 1 1 : ℤ) : ZMod 7)

theorem slash_E (t : ℕ) (ht : t = 1 ∨ t = 7) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 98) :
    ⇑(E t ht) ∣[(1 : ℤ)] mapGL ℝ γ = (χ ^ 3) (d7 γ) • ⇑(E t ht) := by
  let g : Gamma0 98 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (14 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) (χ ^ 3)
      (dvd_t t ht))
  have h1 := coe_diamondOp 1 ((Gamma0Map 98).toHomUnits g) g rfl (E t ht)
  change ⇑(E t ht) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 98).toHomUnits g : (ZMod 98)ˣ) : ZMod 98) = ((γ 1 1 : ℤ) : ZMod 98) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 7 ∣ 98)]
  rfl

theorem slash_A (a b : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 98) :
    ⇑(A a b) ∣[(1 : ℤ)] mapGL ℝ γ = ((χ ^ a) (d7 γ) * (χ ^ b) (d7 γ)) • ⇑(A a b) := by
  let g : Gamma0 98 := ⟨γ, hγ⟩
  have hmem := normalizedCharE1MF_mem_modFormCharSpace (N := 98) (χ ^ a) (χ ^ b) (by norm_num)
  have h1 := coe_diamondOp 1 ((Gamma0Map 98).toHomUnits g) g rfl (A a b)
  change ⇑(A a b) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, A, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hd : (((Gamma0Map 98).toHomUnits g : (ZMod 98)ˣ) : ZMod 98) = ((γ 1 1 : ℤ) : ZMod 98) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 7 ∣ 98)]
  rfl

/-- The lower-right entry of `γ ∈ Γ₀(98)` is a unit modulo `7`. -/
theorem d7_ne_zero (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 98) : d7 γ ≠ 0 := by
  intro h
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc : ((γ 1 0 : ℤ) : ZMod 7) = 0 := by
    have h98 : ((γ 1 0 : ℤ) : ZMod 98) = 0 := (Gamma0_mem).mp hγ
    have := congrArg (ZMod.castHom (by norm_num : 7 ∣ 98) (ZMod 7)) h98
    simpa using this
  have := congrArg (Int.cast : ℤ → ZMod 7) hdet
  push_cast at this
  rw [show ((γ 1 1 : ℤ) : ZMod 7) = d7 γ from rfl, h, hc] at this
  simp at this

/-- The value table of `χᵃ · χᵇ` on the units modulo `7` (`(1, 0)` means `1`). -/
theorem prod_table (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ r : ZMod 7, r ≠ 0 → wmul (chiW a r.val) (chiW b r.val) = (1, 0)) (r : ZMod 7)
    (hr : r ≠ 0) : (χ ^ a) r * (χ ^ b) r = 1 := by
  have e : r = ((r.val : ℕ) : ZMod 7) := (ZMod.natCast_zmod_val r).symm
  rw [e, χpow_natCast a ha, χpow_natCast b hb, ← toC_wmul, h r hr]
  simp [toC_apply]

/-- The same for four characters. -/
theorem prod_table4 (a b c e : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (h : ∀ r : ZMod 7, r ≠ 0 → wmul (wmul (chiW a r.val) (chiW b r.val))
      (wmul (chiW c r.val) (chiW e r.val)) = (1, 0)) (r : ZMod 7)
    (hr : r ≠ 0) : (χ ^ a) r * (χ ^ b) r * ((χ ^ c) r * (χ ^ e) r) = 1 := by
  have e' : r = ((r.val : ℕ) : ZMod 7) := (ZMod.natCast_zmod_val r).symm
  rw [e', χpow_natCast a ha, χpow_natCast b hb, χpow_natCast c hc, χpow_natCast e he,
    ← toC_wmul, ← toC_wmul, ← toC_wmul, h r hr]
  simp [toC_apply]

theorem char_EE (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 98) : (χ ^ 3) (d7 γ) * (χ ^ 3) (d7 γ) = 1 :=
  prod_table 3 3 (by decide) (by decide) (by decide) _ (d7_ne_zero γ hγ)

theorem char_AB (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 98) :
    (χ ^ 1) (d7 γ) * (χ ^ 4) (d7 γ) * ((χ ^ 2) (d7 γ) * (χ ^ 5) (d7 γ)) = 1 :=
  prod_table4 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) _
    (d7_ne_zero γ hγ)

end

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.coeff_E
#print axioms Paper60.OpusBases.X98.coeff_A
#print axioms Paper60.OpusBases.X98.slash_E
#print axioms Paper60.OpusBases.X98.slash_A
#print axioms Paper60.OpusBases.X98.char_AB
