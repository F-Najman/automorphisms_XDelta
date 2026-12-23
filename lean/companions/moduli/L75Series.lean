import L75Data
import Paper60.Row40Hecke.MinusChars
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum

/-! The three odd characters used at level 75. We multiply each normalized
weight-one Eisenstein series by 30 so its coefficients lie in ℤ[i]. -/
set_option autoImplicit false
namespace Paper60.Lemma82.Chart75
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  TauCeti.EisensteinSeries DirichletCharacter ModularForm Paper60.Row40Hecke.Minus
open scoped MatrixGroups ModularForm

def epsilon : MulChar (ZMod 3) GaussianInt where
  toFun a := match a with
    | 0 => 0
    | 1 => 1
    | 2 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

def p : Fin 3 → ℕ := ![5, 5, 3]
instance (a : Fin 3) : NeZero (p a) := ⟨(by decide : ∀ a : Fin 3, p a ≠ 0) a⟩

def chi : (a : Fin 3) → MulChar (ZMod (p a)) GaussianInt
  | 0 => psi5Z
  | 1 => psi5barZ
  | 2 => epsilon

def level (a : Fin 3) (j : Fin 4) : ℕ :=
  (if a = 2 then ![1, 5, 25, 25] else ![1, 3, 5, 15]) j

theorem divides : ∀ a j, level a j * (1 * p a) ∣ 75 := by decide
theorem prime : ∀ a, (p a).Prime := by decide

noncomputable abbrev ch (a : Fin 3) : DirichletCharacter ℂ (p a) :=
  (chi a).ringHomComp GaussianInt.toComplex

theorem prim (a : Fin 3) : (ch a).IsPrimitive := by
  rw [ch, isPrimitive_ringHomComp_iff _ _ GaussianInt.toComplex_injective]
  refine isPrimitive_of_ne_one_of_prime (prime a) fun h ↦ ?_
  have h2 := congrArg (fun χ : DirichletCharacter GaussianInt (p a) ↦ χ (2 : ZMod (p a))) h
  have hu : ∀ b, IsUnit (2 : ZMod (p b)) := by decide
  rw [MulChar.one_apply (hu a)] at h2
  exact (by decide : ∀ b, chi b 2 ≠ 1) a h2

theorem parity (a : Fin 3) : (1 : DirichletCharacter ℂ 1) (-1) * ch a (-1) = -1 := by
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  change GaussianInt.toComplex (chi a (-1)) = _
  rw [(by decide : ∀ b, chi b (-1) = -1) a, map_neg, map_one]

abbrev G1 := (Gamma1 75).map (mapGL ℝ)

noncomputable def E (a : Fin 3) (j : Fin 4) : ModularForm G1 1 :=
  (30 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) (ch a) (level a j) (divides a j)

def leading : Fin 3 → GaussianInt := ![⟨9,3⟩, ⟨9,-3⟩, 5]

def series (a : Fin 3) (j : Fin 4) (n : ℕ) : GaussianInt :=
  if n = 0 then leading a else if level a j ∣ n then
    30 * ∑ d ∈ (n / level a j).divisors, chi a (d : ZMod (p a))
  else 0

def valZ (a : Fin 3) (x : ZMod 75) : GaussianInt := chi a (ZMod.cast x)

theorem dia_E (a : Fin 3) (j : Fin 4) (u : (ZMod 75)ˣ) :
    diamondOp 1 u (E a j) = GaussianInt.toComplex (valZ a u) • E a j := by
  have h := diamondOp_apply_of_mem_modFormCharSpace 1 _ u
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) (ch a) (divides a j))
  rw [E, map_smul, h, MulChar.coe_toUnitHom, MulChar.mul_apply, changeLevel_one,
    MulChar.one_apply (Units.isUnit u), one_mul, changeLevel_eq_cast_of_dvd, smul_comm]
  rfl

theorem leadCheck :
    ∀ a : Fin 3, 15 * (∑ x : ZMod (p a), chi a x * (x.val : GaussianInt)) =
      -((p a : GaussianInt) * leading a) := by decide +kernel

theorem bern (a : Fin 3) :
    (30 : ℂ) * (-(ch a).generalizedBernoulli 1 / 2) = GaussianInt.toComplex (leading a) := by
  have hp : (p a : ℂ) ≠ 0 := by exact_mod_cast (prime a).ne_zero
  have hsum : ∑ x : ZMod (p a), ch a x = 0 := by
    have h := congrArg GaussianInt.toComplex (show ∑ x : ZMod (p a), chi a x = 0 from
      (by decide +kernel : ∀ b : Fin 3, ∑ x : ZMod (p b), chi b x = 0) a)
    rw [map_sum,map_zero] at h
    exact h
  have hs := congrArg GaussianInt.toComplex (leadCheck a)
  simp only [map_mul,map_sum,map_neg,map_natCast,map_ofNat] at hs
  have h0 : ch a 0 = 0 := by
    change GaussianInt.toComplex (chi a 0) = _
    rw [(by decide : ∀ b, chi b 0 = 0) a, map_zero]
  have e : (ch a).generalizedBernoulli 1 =
      (∑ x : ZMod (p a), ch a x * (x.val : ℂ)) / (p a : ℂ) -
        (∑ x : ZMod (p a), ch a x) * 2⁻¹ := by
    rw [generalizedBernoulli, show (algebraMap ℚ ℂ) ((p a : ℚ) ^ (((1 : ℕ) : ℤ) - 1)) = 1 by norm_num,
      one_mul, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Polynomial.bernoulli_one]
    by_cases h : x = 0
    · simp [h,h0]
    · simp [h, mul_sub, mul_div_assoc, -ZMod.natCast_val]
  rw [e, hsum, zero_mul, sub_zero]
  change 15 * (∑ x : ZMod (p a), ch a x * (x.val : ℂ)) =
    -((p a : ℂ) * GaussianInt.toComplex (leading a)) at hs
  field_simp
  linear_combination -2 * hs

theorem coeff_E (a : Fin 3) (j : Fin 4) (n : ℕ) :
    (qExpansion 1 (E a j : ℍ → ℂ)).coeff n = GaussianInt.toComplex (series a j n) := by
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 75), PowerSeries.coeff_smul, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ (parity a) (prim a)]
    simpa only [series, (prime a).ne_one, ↓reduceIte, zero_add] using bern a
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ (parity a) (prim a) hn]
    simp only [series, hn, ↓reduceIte]
    split
    · rw [twistedDivisorSum_apply, map_mul, map_ofNat, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, pow_zero, mul_one]
      rfl
    · rw [map_zero, mul_zero]

end Paper60.Lemma82.Chart75
