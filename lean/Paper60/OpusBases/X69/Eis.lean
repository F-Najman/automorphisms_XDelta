import Paper60.OpusBases.X69.Data
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # Weight-one Eisenstein series of level 69 with the character `(·/23)`

`χ = (·/23) = (−23/·)` is the odd quadratic character modulo `23`, with `B₁,χ = −3`
(`bernoulli`; `h(−23) = 3`). For `t ∈ {1, 3}` the series
`E t = 2E₁^{1,χ}(tτ) = 3 + 2 Σ_{m ≥ 1} (Σ_{d ∣ m} χ(d)) q^{tm}` is a weight-one form on `Γ₁(69)`
with coefficients `eZ t` (`coeff_E`). Under `γ ∈ Γ₀(69)` it is multiplied by `χ(d)` (`slash_E`),
`d` the lower-right entry of `γ`. -/

namespace Paper60.OpusBases.X69

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### The character -/

private instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `χ = (·/23)` as a Dirichlet character. -/
def χ : DirichletCharacter ℂ 23 where
  toFun a := (chiZ a.val : ℂ)
  map_one' := by
    have h : chiZ (1 : ZMod 23).val = 1 := by decide
    change ((chiZ (1 : ZMod 23).val : ℤ) : ℂ) = 1
    rw [h, Int.cast_one]
  map_mul' a b := by
    have h : ∀ a b : ZMod 23, chiZ (a * b).val = chiZ a.val * chiZ b.val := by decide +kernel
    change ((chiZ (a * b).val : ℤ) : ℂ) = (chiZ a.val : ℂ) * (chiZ b.val : ℂ)
    rw [h, Int.cast_mul]
  map_nonunit' a ha := by
    have h0 : a = 0 := by
      by_contra h
      exact ha (Ne.isUnit h)
    subst h0
    have h : chiZ (0 : ZMod 23).val = 0 := by decide
    change ((chiZ (0 : ZMod 23).val : ℤ) : ℂ) = 0
    rw [h, Int.cast_zero]

theorem χ_apply (a : ZMod 23) : χ a = (chiZ a.val : ℂ) := rfl

theorem χ_natCast (d : ℕ) : χ (d : ZMod 23) = (chiZ d : ℂ) := by
  rw [χ_apply, ZMod.val_natCast]
  simp only [chiZ, Nat.mod_mod]

theorem χ_neg_one : χ (-1) = -1 := by
  have h : chiZ (-1 : ZMod 23).val = -1 := by decide
  rw [χ_apply, h, Int.cast_neg, Int.cast_one]

theorem χ_ne_one : χ ≠ 1 := by
  intro h
  have h5 := congrArg (fun ψ : DirichletCharacter ℂ 23 ↦ ψ 5) h
  have hu : IsUnit (5 : ZMod 23) := Ne.isUnit (by decide)
  have hc : chiZ (5 : ZMod 23).val = -1 := by decide
  simp only [MulChar.one_apply hu, χ_apply, hc] at h5
  norm_num at h5

theorem χ_isPrimitive : χ.IsPrimitive :=
  DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num) χ_ne_one

theorem parity : (1 : DirichletCharacter ℂ 1) (-1) * χ (-1) = -1 := by
  rw [χ_neg_one, MulChar.one_apply (isUnit_one.neg)]
  ring

/-- `B₁,χ = −3`. -/
theorem bernoulli : χ.generalizedBernoulli 1 = -3 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one χ_ne_one]
  change ∑ a : Fin 23, (chiZ a.val : ℂ) * algebraMap ℚ ℂ ((a.val : ℚ) / ((23 : ℕ) : ℚ)) = -3
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (chiZ a : ℂ) * algebraMap ℚ ℂ ((a : ℚ) / ((23 : ℕ) : ℚ)))]
  simp [Finset.sum_range_succ, chiZ]
  norm_num

/-! ### The series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 69).map (mapGL ℝ)

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 69

theorem dvd_t (t : ℕ) (ht : t = 1 ∨ t = 3) : t * (1 * 23) ∣ 69 := by
  rcases ht with rfl | rfl <;> decide

/-- `E t = 2E₁^{1,χ}(tτ)`. -/
def E (t : ℕ) (ht : t = 1 ∨ t = 3) : ModularForm G1 1 :=
  (2 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) χ t (dvd_t t ht)

theorem coeff_E (t : ℕ) (ht : t = 1 ∨ t = 3) (n : ℕ) :
    (qExpansion 1 (E t ht)).coeff n = (eZ t n : ℂ) := by
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G1,
    PowerSeries.coeff_smul, smul_eq_mul, eZ]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ parity χ_isPrimitive, bernoulli]
    norm_num
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ parity χ_isPrimitive hn, ite_eq_right hn]
    by_cases ht' : t ∣ n
    · rw [ite_eq_left ht', ite_eq_left ht', DirichletCharacter.twistedDivisorSum_apply, divZ]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, pow_zero, mul_one, χ_natCast]
    · rw [ite_eq_right ht', ite_eq_right ht']
      simp

/-! ### Transformation under `Γ₀(69)` -/

/-- The sign `χ(d)` of `γ ∈ Γ₀(69)`. -/
def sgn (γ : SL(2, ℤ)) : ℂ := χ ((γ 1 1 : ℤ) : ZMod 23)

theorem sgn_sq (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 69) : sgn γ ^ 2 = 1 := by
  let g : Gamma0 69 := ⟨γ, hγ⟩
  have hd : (((Gamma0Map 69).toHomUnits g : (ZMod 69)ˣ) : ZMod 69) = ((γ 1 1 : ℤ) : ZMod 69) :=
    rfl
  have h := ((Gamma0Map 69).toHomUnits g).isUnit
  rw [hd] at h
  have h' := h.map (ZMod.castHom (by norm_num : 23 ∣ 69) (ZMod 23))
  rw [ZMod.castHom_apply, ZMod.cast_intCast (by norm_num : 23 ∣ 69)] at h'
  have key : ∀ x : ZMod 23, x ≠ 0 → chiZ x.val * chiZ x.val = 1 := by decide
  unfold sgn
  rw [χ_apply, sq, ← Int.cast_mul, key _ h'.ne_zero, Int.cast_one]

theorem slash_E (t : ℕ) (ht : t = 1 ∨ t = 3) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 69) :
    ⇑(E t ht) ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • ⇑(E t ht) := by
  let g : Gamma0 69 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (2 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) χ (dvd_t t ht))
  have h1 := coe_diamondOp 1 ((Gamma0Map 69).toHomUnits g) g rfl (E t ht)
  change ⇑(E t ht) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 69).toHomUnits g : (ZMod 69)ˣ) : ZMod 69) = ((γ 1 1 : ℤ) : ZMod 69) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 23 ∣ 69)]
  rfl

end

end Paper60.OpusBases.X69

#print axioms Paper60.OpusBases.X69.coeff_E
#print axioms Paper60.OpusBases.X69.slash_E
