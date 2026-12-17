import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # A weight-one Eisenstein series of level 44 with the character `(·/11)`

`χ = (·/11)` is the odd quadratic character modulo `11`. The series
`E = 2E₁^{1,χ}(2τ) = 1 + 2 Σ_{m ≥ 1} (Σ_{d ∣ m} χ(d)) q^{2m}` is a weight-one form on `Γ₁(44)`
(`coeff_E`). Under `γ ∈ Γ₀(44)` it is multiplied by `χ(d)` (`slash_E`). Multiplied by the
weight-one cusp form `η(2τ)η(22τ)`, which has the same nebentypus, it gives the newform of level
44 (`X44.Forms`). -/

namespace Paper60.OpusBases.X44

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### The character -/

/-- The Legendre symbol `(d/11)`. -/
def chiZ (d : ℕ) : ℤ :=
  (![0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1] : Fin 11 → ℤ) ⟨d % 11, Nat.mod_lt _ (by norm_num)⟩

private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- `χ = (·/11)` as a Dirichlet character. -/
def χ : DirichletCharacter ℂ 11 where
  toFun a := (chiZ a.val : ℂ)
  map_one' := by
    have h : chiZ (1 : ZMod 11).val = 1 := by decide
    change ((chiZ (1 : ZMod 11).val : ℤ) : ℂ) = 1
    rw [h, Int.cast_one]
  map_mul' a b := by
    have h : ∀ a b : ZMod 11, chiZ (a * b).val = chiZ a.val * chiZ b.val := by decide
    change ((chiZ (a * b).val : ℤ) : ℂ) = (chiZ a.val : ℂ) * (chiZ b.val : ℂ)
    rw [h, Int.cast_mul]
  map_nonunit' a ha := by
    have h0 : a = 0 := by
      by_contra h
      exact ha (Ne.isUnit h)
    subst h0
    have h : chiZ (0 : ZMod 11).val = 0 := by decide
    change ((chiZ (0 : ZMod 11).val : ℤ) : ℂ) = 0
    rw [h, Int.cast_zero]

theorem χ_apply (a : ZMod 11) : χ a = (chiZ a.val : ℂ) := rfl

theorem χ_natCast (d : ℕ) : χ (d : ZMod 11) = (chiZ d : ℂ) := by
  rw [χ_apply, ZMod.val_natCast]
  simp only [chiZ, Nat.mod_mod]

theorem χ_neg_one : χ (-1) = -1 := by
  have h : chiZ (-1 : ZMod 11).val = -1 := by decide
  rw [χ_apply, h, Int.cast_neg, Int.cast_one]

theorem χ_ne_one : χ ≠ 1 := by
  intro h
  have h2 := congrArg (fun ψ : DirichletCharacter ℂ 11 ↦ ψ 2) h
  have hu : IsUnit (2 : ZMod 11) := Ne.isUnit (by decide)
  have hc : chiZ (2 : ZMod 11).val = -1 := by decide
  simp only [MulChar.one_apply hu, χ_apply, hc] at h2
  norm_num at h2

theorem χ_isPrimitive : χ.IsPrimitive :=
  DirichletCharacter.isPrimitive_of_ne_one_of_prime (by norm_num) χ_ne_one

theorem parity : (1 : DirichletCharacter ℂ 1) (-1) * χ (-1) = -1 := by
  rw [χ_neg_one, MulChar.one_apply (isUnit_one.neg)]
  ring

/-- `B₁,χ = −1`. -/
theorem bernoulli : χ.generalizedBernoulli 1 = -1 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one χ_ne_one]
  change ∑ a : Fin 11, (chiZ a.val : ℂ) * algebraMap ℚ ℂ ((a.val : ℚ) / ((11 : ℕ) : ℚ)) = -1
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (chiZ a : ℂ) * algebraMap ℚ ℂ ((a : ℚ) / ((11 : ℕ) : ℚ)))]
  simp [Finset.sum_range_succ, chiZ]
  norm_num

/-! ### The series -/

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 44).map (mapGL ℝ)

theorem dvd_two : 2 * (1 * 11) ∣ 44 := by norm_num

/-- `E = 2E₁^{1,χ}(2τ)`. -/
def E : ModularForm G1 1 :=
  (2 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) χ 2 dvd_two

/-- `Σ_{d ∣ m} χ(d)`. -/
def divZ (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chiZ d

/-- The coefficients of `E`. -/
def eZ (n : ℕ) : ℤ := if n = 0 then 1 else if 2 ∣ n then 2 * divZ (n / 2) else 0

theorem coeff_E (n : ℕ) : (qExpansion 1 E).coeff n = (eZ n : ℂ) := by
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 44), PowerSeries.coeff_smul, smul_eq_mul, eZ]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ parity χ_isPrimitive, bernoulli]
    norm_num
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ parity χ_isPrimitive hn, ite_eq_right hn]
    by_cases h2 : 2 ∣ n
    · rw [ite_eq_left h2, ite_eq_left h2, DirichletCharacter.twistedDivisorSum_apply, divZ]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, pow_zero, mul_one, χ_natCast]
    · rw [ite_eq_right h2, ite_eq_right h2]
      simp

/-! ### Transformation under `Γ₀(44)` -/

/-- The sign `χ(d)` of `γ ∈ Γ₀(44)`. -/
def sgn (γ : SL(2, ℤ)) : ℂ := χ ((γ 1 1 : ℤ) : ZMod 11)

theorem sgn_sq (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 44) : sgn γ ^ 2 = 1 := by
  let g : Gamma0 44 := ⟨γ, hγ⟩
  have hd : (((Gamma0Map 44).toHomUnits g : (ZMod 44)ˣ) : ZMod 44) = ((γ 1 1 : ℤ) : ZMod 44) :=
    rfl
  have h := ((Gamma0Map 44).toHomUnits g).isUnit
  rw [hd] at h
  have h' := h.map (ZMod.castHom (by norm_num : 11 ∣ 44) (ZMod 11))
  rw [ZMod.castHom_apply, ZMod.cast_intCast (by norm_num : 11 ∣ 44)] at h'
  have key : ∀ x : ZMod 11, x ≠ 0 → chiZ x.val * chiZ x.val = 1 := by decide
  unfold sgn
  rw [χ_apply, sq, ← Int.cast_mul, key _ h'.ne_zero, Int.cast_one]

theorem slash_E (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 44) :
    ⇑E ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • ⇑E := by
  let g : Gamma0 44 := ⟨γ, hγ⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (2 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) χ dvd_two)
  have h1 := coe_diamondOp 1 ((Gamma0Map 44).toHomUnits g) g rfl E
  change ⇑E ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 44).toHomUnits g : (ZMod 44)ˣ) : ZMod 44) = ((γ 1 1 : ℤ) : ZMod 44) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 11 ∣ 44)]
  rfl

end

end Paper60.OpusBases.X44

#print axioms Paper60.OpusBases.X44.coeff_E
#print axioms Paper60.OpusBases.X44.slash_E
