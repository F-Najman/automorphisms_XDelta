import Paper60.Row48Hecke.FormsModular

/-! # ⟨5⟩ and ⟨11⟩ on the 13 level-48 eta quotients (Worker 1)

Copies of the private character-value lemmas of `Paper60/Row48Hecke/FormsModular.lean`, for the
units 5 and 11. Each eta quotient has a quadratic nebentypus (`plusChar i`, `minusChar i`); ⟨u⟩ acts
on it by the character value. Signs (⟨5⟩, ⟨11⟩): plus pieces P0,P1,P2: (1,1); P3,P4: (−1,1);
minus pieces M0..M3: (−1,−1); M4..M7: (1,−1). -/

namespace Paper60.Lemma82.Char48

open Paper60.Row48Hecke
open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

/-- `⟨5⟩` modulo 48. -/
def d5 : (ZMod 48)ˣ := ZMod.unitOfCoprime 5 (by decide)
/-- `⟨11⟩` modulo 48. -/
def u11 : (ZMod 48)ˣ := ZMod.unitOfCoprime 11 (by decide)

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
    ∀ (j : Fin 2) (δ : ℕ), δ ∈ (48 : ℕ).divisors → (δ : ℤ).gcd (![(5 : ℤ), 11] j) = 1 := by
  decide +kernel

theorem coe_d5 : (((![(5 : ℤ), 11] 0 : ℤ) : ZMod 48)) = (d5 : ZMod 48) := by decide +kernel
theorem coe_u11 : (((![(5 : ℤ), 11] 1 : ℤ) : ZMod 48)) = (u11 : ZMod 48) := by decide +kernel

/-- Signs of ⟨5⟩ (j = 0) and ⟨11⟩ (j = 1) on the plus pieces. -/
def plusSign : Fin 5 → Fin 2 → ℤ := ![![1, 1], ![1, 1], ![1, 1], ![-1, 1], ![-1, 1]]
/-- Signs of ⟨5⟩ (j = 0) and ⟨11⟩ (j = 1) on the minus pieces. -/
def minusSign : Fin 8 → Fin 2 → ℤ :=
  ![![-1, -1], ![-1, -1], ![-1, -1], ![-1, -1], ![1, -1], ![1, -1], ![1, -1], ![1, -1]]

private theorem plus_product_small :
    ∀ (i : Fin 5) (j : Fin 2),
      (∏ δ ∈ (48 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(5 : ℤ), 11] j) ^ (plusExponent i δ % 2).toNat) = plusSign i j := by
  decide +kernel

private theorem minus_product_small :
    ∀ (i : Fin 8) (j : Fin 2),
      (∏ δ ∈ (48 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(5 : ℤ), 11] j) ^ (minusExponent i δ % 2).toNat) = minusSign i j := by
  decide +kernel

theorem plus_char_value (i : Fin 5) (j : Fin 2) (u : (ZMod 48)ˣ)
    (hu : (((![(5 : ℤ), 11] j : ℤ) : ZMod 48)) = (u : ZMod 48)) :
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

theorem minus_char_value (i : Fin 8) (j : Fin 2) (u : (ZMod 48)ˣ)
    (hu : (((![(5 : ℤ), 11] j : ℤ) : ZMod 48)) = (u : ZMod 48)) :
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
theorem dia_plusPiece (i : Fin 5) (j : Fin 2) (u : (ZMod 48)ˣ)
    (hu : (((![(5 : ℤ), 11] j : ℤ) : ZMod 48)) = (u : ZMod 48)) :
    diamondH gamma1_le_row23 row23_le_gamma0 u (plusPiece i) =
      ((plusSign i j : ℤ) : ℂ) • plusPiece i := by
  apply resH_injective gamma1_le_row23
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 48) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 48 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    ((plusSign i j : ℤ) : ℂ) • (fun τ : ℍ ↦ etaQuotient 48 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i j u hu]

/-- ⟨u⟩ (u ≡ 5 or 11) acts on the minus eta quotient `i` by `minusSign i j`. -/
theorem dia_minusPiece (i : Fin 8) (j : Fin 2) (u : (ZMod 48)ˣ)
    (hu : (((![(5 : ℤ), 11] j : ℤ) : ZMod 48)) = (u : ZMod 48)) :
    diamondH gamma1_le_row23 row23_le_gamma0 u (minusPiece i) =
      ((minusSign i j : ℤ) : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_row23
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 48) (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 48 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    ((minusSign i j : ℤ) : ℂ) • (fun τ : ℍ ↦ etaQuotient 48 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i j u hu]

theorem d5_plusPiece (i : Fin 5) :
    diamondH gamma1_le_row23 row23_le_gamma0 d5 (plusPiece i) =
      ((plusSign i 0 : ℤ) : ℂ) • plusPiece i := dia_plusPiece i 0 d5 coe_d5
theorem u11_plusPiece (i : Fin 5) :
    diamondH gamma1_le_row23 row23_le_gamma0 u11 (plusPiece i) =
      ((plusSign i 1 : ℤ) : ℂ) • plusPiece i := dia_plusPiece i 1 u11 coe_u11
theorem d5_minusPiece (i : Fin 8) :
    diamondH gamma1_le_row23 row23_le_gamma0 d5 (minusPiece i) =
      ((minusSign i 0 : ℤ) : ℂ) • minusPiece i := dia_minusPiece i 0 d5 coe_d5
theorem u11_minusPiece (i : Fin 8) :
    diamondH gamma1_le_row23 row23_le_gamma0 u11 (minusPiece i) =
      ((minusSign i 1 : ℤ) : ℂ) • minusPiece i := dia_minusPiece i 1 u11 coe_u11

end Paper60.Lemma82.Char48

#print axioms Paper60.Lemma82.Char48.d5_plusPiece
#print axioms Paper60.Lemma82.Char48.u11_plusPiece
#print axioms Paper60.Lemma82.Char48.d5_minusPiece
#print axioms Paper60.Lemma82.Char48.u11_minusPiece
