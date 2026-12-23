import Paper60.Row72Hecke.FormsModular

/-! # ⟨31⟩ on the 25 level-72 eta quotients (Worker 1)

Copies of the private character-value lemmas of `Paper60/Row72Hecke/FormsModular.lean`, for the
unit 31 (both columns of the sign tables refer to 31). Each eta quotient has a quadratic nebentypus (`plusChar i`, `minusChar i`); ⟨u⟩ acts
on it by the character value. ⟨31⟩ = +1 on plus pieces 0–4 and minus pieces 0–7, −1 on
plus pieces 5–8 and minus pieces 8–15. -/

namespace Paper60.Lemma82.Char72

open Paper60.Row72Hecke
open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

/-- `⟨31⟩` modulo 72. -/
def u31 : (ZMod 72)ˣ := ZMod.unitOfCoprime 31 (by decide)

private theorem kroneckerSym_zpow_reduce {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

private theorem gcd_small :
    ∀ (j : Fin 2) (δ : ℕ), δ ∈ (72 : ℕ).divisors → (δ : ℤ).gcd (![(31 : ℤ), 31] j) = 1 := by
  decide +kernel

theorem coe_u31 : (((![(31 : ℤ), 31] 0 : ℤ) : ZMod 72)) = (u31 : ZMod 72) := by decide +kernel

/-- Signs of ⟨5⟩ (j = 0) and ⟨11⟩ (j = 1) on the plus pieces. -/
def plusSign : Fin 9 → Fin 2 → ℤ :=
  ![![1, 1], ![1, 1], ![1, 1], ![1, 1], ![1, 1], ![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1]]
/-- Signs of ⟨5⟩ (j = 0) and ⟨11⟩ (j = 1) on the minus pieces. -/
def minusSign : Fin 16 → Fin 2 → ℤ :=
  ![![1, 1], ![1, 1], ![1, 1], ![1, 1], ![1, 1], ![1, 1], ![1, 1], ![1, 1],
    ![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1]]

private theorem plus_product_small :
    ∀ (i : Fin 9) (j : Fin 2),
      (∏ δ ∈ (72 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(31 : ℤ), 31] j) ^ (plusExponent i δ % 2).toNat) = plusSign i j := by
  decide +kernel

private theorem minus_product_small :
    ∀ (i : Fin 16) (j : Fin 2),
      (∏ δ ∈ (72 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(31 : ℤ), 31] j) ^ (minusExponent i δ % 2).toNat) = minusSign i j := by
  decide +kernel

theorem plus_char_value (i : Fin 9) (j : Fin 2) (u : (ZMod 72)ˣ)
    (hu : (((![(31 : ℤ), 31] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
    (plusChar i u : ℂ) = ((plusSign i j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (plus_weight i) (plus_first_congruence i) (plus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (plus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (plusExponent i δ)

theorem minus_char_value (i : Fin 16) (j : Fin 2) (u : (ZMod 72)ˣ)
    (hu : (((![(31 : ℤ), 31] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
    (minusChar i u : ℂ) = ((minusSign i j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (minus_weight i) (minus_first_congruence i) (minus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (minus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (minusExponent i δ)

/-- ⟨u⟩ (u ≡ 5 or 11) acts on the plus eta quotient `i` by `plusSign i j`. -/
theorem dia_plusPiece (i : Fin 9) (j : Fin 2) (u : (ZMod 72)ˣ)
    (hu : (((![(31 : ℤ), 31] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
    diamondH gamma1_le_row34 row34_le_gamma0 u (plusPiece i) =
      ((plusSign i j : ℤ) : ℂ) • plusPiece i := by
  apply resH_injective gamma1_le_row34
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 72) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 72 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    ((plusSign i j : ℤ) : ℂ) • (fun τ : ℍ ↦ etaQuotient 72 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i j u hu]

/-- ⟨u⟩ (u ≡ 5 or 11) acts on the minus eta quotient `i` by `minusSign i j`. -/
theorem dia_minusPiece (i : Fin 16) (j : Fin 2) (u : (ZMod 72)ˣ)
    (hu : (((![(31 : ℤ), 31] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
    diamondH gamma1_le_row34 row34_le_gamma0 u (minusPiece i) =
      ((minusSign i j : ℤ) : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_row34
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 72) (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 72 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    ((minusSign i j : ℤ) : ℂ) • (fun τ : ℍ ↦ etaQuotient 72 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i j u hu]

theorem u31_plusPiece (i : Fin 9) :
    diamondH gamma1_le_row34 row34_le_gamma0 u31 (plusPiece i) =
      ((plusSign i 0 : ℤ) : ℂ) • plusPiece i := dia_plusPiece i 0 u31 coe_u31
theorem u31_minusPiece (i : Fin 16) :
    diamondH gamma1_le_row34 row34_le_gamma0 u31 (minusPiece i) =
      ((minusSign i 0 : ℤ) : ℂ) • minusPiece i := dia_minusPiece i 0 u31 coe_u31

end Paper60.Lemma82.Char72

#print axioms Paper60.Lemma82.Char72.u31_plusPiece
#print axioms Paper60.Lemma82.Char72.u31_minusPiece
