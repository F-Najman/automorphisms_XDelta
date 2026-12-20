import Paper60.OpusBases.T1R32.ProdData
import Paper60.OpusBases.X69.Eis

/-! # Weight-one Eisenstein series of level 69 with the character `(−3/·)`, Table 1 row 32

`χ₃ = (−3/·) = (·/3)` is the odd quadratic character modulo `3`, with `B₁,χ₃ = −1/3`
(`bernoulli3`). For `t ∈ {1, 23}` the series
`F t = 6E₁^{1,χ₃}(tτ) = 1 + 6 Σ_{m ≥ 1} (Σ_{d ∣ m} χ₃(d)) q^{tm}` is a weight-one form on `Γ₁(69)`
with coefficients `fZ t` (`coeff_F`; `F 1` is the theta series of the `A₂` lattice). Under
`γ ∈ Γ₀(69)` it is multiplied by `χ₃(d)` (`slash_F`), `d` the lower-right entry of `γ`. -/

namespace Paper60.OpusBases.T1R32

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### The character -/

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `χ₃ = (−3/·)` as a Dirichlet character. -/
def χ3 : DirichletCharacter ℂ 3 where
  toFun a := (chi3Z a.val : ℂ)
  map_one' := by
    have h : chi3Z (1 : ZMod 3).val = 1 := by decide
    change ((chi3Z (1 : ZMod 3).val : ℤ) : ℂ) = 1
    rw [h, Int.cast_one]
  map_mul' a b := by
    have h : ∀ a b : ZMod 3, chi3Z (a * b).val = chi3Z a.val * chi3Z b.val := by decide +kernel
    change ((chi3Z (a * b).val : ℤ) : ℂ) = (chi3Z a.val : ℂ) * (chi3Z b.val : ℂ)
    rw [h, Int.cast_mul]
  map_nonunit' a ha := by
    have h0 : a = 0 := by
      by_contra h
      exact ha (Ne.isUnit h)
    subst h0
    have h : chi3Z (0 : ZMod 3).val = 0 := by decide
    change ((chi3Z (0 : ZMod 3).val : ℤ) : ℂ) = 0
    rw [h, Int.cast_zero]

theorem χ3_apply (a : ZMod 3) : χ3 a = (chi3Z a.val : ℂ) := rfl

theorem χ3_natCast (d : ℕ) : χ3 (d : ZMod 3) = (chi3Z d : ℂ) := by
  rw [χ3_apply, ZMod.val_natCast]
  simp only [chi3Z, Nat.mod_mod]

theorem χ3_neg_one : χ3 (-1) = -1 := by
  have h : chi3Z (-1 : ZMod 3).val = -1 := by decide
  rw [χ3_apply, h, Int.cast_neg, Int.cast_one]

theorem χ3_ne_one : χ3 ≠ 1 := by
  intro h
  have h2 := congrArg (fun ψ : DirichletCharacter ℂ 3 ↦ ψ 2) h
  have hu : IsUnit (2 : ZMod 3) := Ne.isUnit (by decide)
  have hc : chi3Z (2 : ZMod 3).val = -1 := by decide
  simp only [MulChar.one_apply hu, χ3_apply, hc] at h2
  norm_num at h2

theorem χ3_isPrimitive : χ3.IsPrimitive :=
  DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num) χ3_ne_one

theorem parity3 : (1 : DirichletCharacter ℂ 1) (-1) * χ3 (-1) = -1 := by
  rw [χ3_neg_one, MulChar.one_apply (isUnit_one.neg)]
  ring

/-- `B₁,χ₃ = −1/3`. -/
theorem bernoulli3 : χ3.generalizedBernoulli 1 = -1 / 3 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one χ3_ne_one]
  change ∑ a : Fin 3, (chi3Z a.val : ℂ) * algebraMap ℚ ℂ ((a.val : ℚ) / ((3 : ℕ) : ℚ)) = -1 / 3
  rw [Fin.sum_univ_eq_sum_range
    (fun a ↦ (chi3Z a : ℂ) * algebraMap ℚ ℂ ((a : ℚ) / ((3 : ℕ) : ℚ)))]
  simp [Finset.sum_range_succ, chi3Z]
  norm_num

/-! ### The series -/

theorem dvd_t3 (t : ℕ) (ht : t = 1 ∨ t = 23) : t * (1 * 3) ∣ 69 := by
  rcases ht with rfl | rfl <;> decide

/-- `F t = 6E₁^{1,χ₃}(tτ)`. -/
def F (t : ℕ) (ht : t = 1 ∨ t = 23) : ModularForm X69.G1 1 :=
  (6 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) χ3 t (dvd_t3 t ht)

theorem coeff_F (t : ℕ) (ht : t = 1 ∨ t = 23) (n : ℕ) :
    (qExpansion 1 (F t ht)).coeff n = (fZ t n : ℂ) := by
  rw [F, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos X69.one_mem_G1,
    PowerSeries.coeff_smul, smul_eq_mul, fZ]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ parity3 χ3_isPrimitive, bernoulli3]
    norm_num
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ parity3 χ3_isPrimitive hn, ite_eq_right hn]
    by_cases ht' : t ∣ n
    · rw [ite_eq_left ht', ite_eq_left ht', DirichletCharacter.twistedDivisorSum_apply, div3Z]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, pow_zero, mul_one, χ3_natCast]
    · rw [ite_eq_right ht', ite_eq_right ht']
      simp

/-! ### Transformation under `Γ₀(69)` -/

/-- The sign `χ₃(d)` of `γ ∈ Γ₀(69)`. -/
def sgn3 (γ : SL(2, ℤ)) : ℂ := χ3 ((γ 1 1 : ℤ) : ZMod 3)

theorem slash_F (t : ℕ) (ht : t = 1 ∨ t = 23) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 69) :
    ⇑(F t ht) ∣[(1 : ℤ)] mapGL ℝ γ = sgn3 γ • ⇑(F t ht) := by
  let g : Gamma0 69 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (6 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) χ3 (dvd_t3 t ht))
  have h1 := coe_diamondOp 1 ((Gamma0Map 69).toHomUnits g) g rfl (F t ht)
  change ⇑(F t ht) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, F, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 69).toHomUnits g : (ZMod 69)ˣ) : ZMod 69) = ((γ 1 1 : ℤ) : ZMod 69) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 3 ∣ 69)]
  rfl

/-! ### The character `χ₆₉ = (−23/·)(−3/·)` -/

/-- `χ₆₉` on residues modulo 69. -/
def chi69Z (x : ZMod 69) : ℤ :=
  X69.chiZ ((x.cast : ZMod 23)).val * chi3Z ((x.cast : ZMod 3)).val

/-- The product of the two signs is `χ₆₉(d)`. -/
theorem sgn_mul_sgn3 (γ : SL(2, ℤ)) :
    X69.sgn γ * sgn3 γ = (chi69Z ((γ 1 1 : ℤ) : ZMod 69) : ℂ) := by
  rw [X69.sgn, sgn3, X69.χ_apply, χ3_apply, chi69Z,
    ZMod.cast_intCast (by norm_num : 23 ∣ 69), ZMod.cast_intCast (by norm_num : 3 ∣ 69),
    Int.cast_mul]

end

end Paper60.OpusBases.T1R32

#print axioms Paper60.OpusBases.T1R32.coeff_F
#print axioms Paper60.OpusBases.T1R32.slash_F
