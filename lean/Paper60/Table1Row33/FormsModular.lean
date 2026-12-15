import Paper60.Row72Hecke.FormsData
import Paper60.EtaQuotientForms
import Paper60.Table1Row33.Genus
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # Thirteen level-72 eta quotients are cusp forms on Γ_Δ(72), Table 1 row 33

Row 33 uses the plus forms 0–4 (trivial character) and the minus forms 8–15 (character (6/·)) of
`certificates/row72hecke/level72.py`; their exponents and series are those of
`Row72Hecke.FormsData`. We check them directly as weight-two cusp forms on Γ_Δ(72), with their
nebentypus trivial on the generators −1, 23, 53, 1 of Δ. The relative diamond δ = ⟨37⟩ acts by +1
on the plus forms and by −1 on the minus forms.
-/

namespace Paper60.Table1Row33

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 72)ˣ := L72b.Da

/-! ### The subfamily of the row-34 forms -/

/-- The plus forms of row 33 among the row-34 plus forms. -/
def plusIdx : Fin 5 → Fin 9 := ![0, 1, 2, 3, 4]

/-- The minus forms of row 33 among the row-34 minus forms. -/
def minusIdx : Fin 8 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15]

def plusExponent (i : Fin 5) (d : ℕ) : ℤ := Row72Hecke.plusExponent (plusIdx i) d
def plusOrder (i : Fin 5) : ℕ := Row72Hecke.plusOrder (plusIdx i)
noncomputable def plusSeries (i : Fin 5) : PowerSeries ℤ := Row72Hecke.plusSeries (plusIdx i)

theorem plus_order_infinity (i : Fin 5) :
    ∑ d ∈ (72 : ℕ).divisors, (d : ℤ) * plusExponent i d = 24 * (plusOrder i : ℤ) :=
  Row72Hecke.plus_order_infinity (plusIdx i)

def minusExponent (i : Fin 8) (d : ℕ) : ℤ := Row72Hecke.minusExponent (minusIdx i) d
def minusOrder (i : Fin 8) : ℕ := Row72Hecke.minusOrder (minusIdx i)
noncomputable def minusSeries (i : Fin 8) : PowerSeries ℤ := Row72Hecke.minusSeries (minusIdx i)

theorem minus_order_infinity (i : Fin 8) :
    ∑ d ∈ (72 : ℕ).divisors, (d : ℤ) * minusExponent i d = 24 * (minusOrder i : ℤ) :=
  Row72Hecke.minus_order_infinity (minusIdx i)

theorem gamma1_le_row33 : Gamma1 72 ≤ gammaDelta 72 Da := gamma1_le_gammaDelta 72 Da
theorem row33_le_gamma0 : gammaDelta 72 Da ≤ Gamma0 72 := gammaDelta_le_gamma0 72 Da

/-- Weight-two cusp forms on X_Δ(72). -/
abbrev SX := SH (gammaDelta 72 Da)

/-- The relative diamond class of 37 modulo 72. -/
def d37 : (ZMod 72)ˣ := ZMod.unitOfCoprime 37 (by decide)

/-- The relative diamond δ = ⟨37⟩ on S₂(Γ_Δ(72)). -/
noncomputable def delta : Module.End ℂ SX := diamondH gamma1_le_row33 row33_le_gamma0 d37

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
    ∀ (j : Fin 5) (δ : ℕ), δ ∈ (72 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 23, 53, 1, 37] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 72)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 33).unit₁, (NormalizerLean.Table1.entries 33).unit₂,
    (NormalizerLean.Table1.entries 33).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 23, 53, 1, 37] j.castSucc : ℤ) : ZMod 72)) =
      (generator j : ZMod 72) := by
  decide +kernel

private theorem coe_d37 : (((![(-1 : ℤ), 23, 53, 1, 37] 4 : ℤ) : ZMod 72)) = (d37 : ZMod 72) := by
  decide +kernel


/-! ### The plus family -/

theorem plus_weight :
    ∀ i : Fin 5, (∑ δ ∈ (72 : ℕ).divisors, plusExponent i δ) = 2 * 2 := by decide +kernel

theorem plus_first_congruence (i : Fin 5) :
    (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, (δ : ℤ) * plusExponent i δ :=
  ⟨_, plus_order_infinity i⟩

theorem plus_second_congruence :
    ∀ i : Fin 5, (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, ((72 / δ : ℕ) : ℤ) * plusExponent i δ := by
  decide +kernel

theorem plus_positive_orders :
    ∀ (i : Fin 5) (d : ℕ), d ∈ (72 : ℕ).divisors → 0 < etaQuotientOrder 72 (plusExponent i) d := by
  decide +kernel

/-- The plus character, as a unit-valued character. -/
noncomputable abbrev plusChar (i : Fin 5) :=
  etaQuotientChar 72 (plusExponent i) 2 (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)

private theorem plus_product_small :
    ∀ (i : Fin 5) (j : Fin 5),
      (∏ δ ∈ (72 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 23, 53, 1, 37] j) ^ (plusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, 1] j := by
  decide +kernel

private theorem plus_char_value (i : Fin 5) (j : Fin 5) (u : (ZMod 72)ˣ)
    (hu : (((![(-1 : ℤ), 23, 53, 1, 37] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
    (plusChar i u : ℂ) = ((![1, 1, 1, 1, 1] j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (plus_weight i) (plus_first_congruence i) (plus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (plus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (plusExponent i δ)

theorem plus_char_one_on_delta (i : Fin 5) : Da ≤ (plusChar i).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  have h (j : Fin 4) : plusChar i (generator j) = 1 := by
    apply Units.ext
    rw [plus_char_value i j.castSucc _ (coe_generator j), Units.val_one]
    fin_cases j <;> rfl
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (h 0)
  · exact MonoidHom.mem_ker.mpr (h 1)
  · exact MonoidHom.mem_ker.mpr (h 2)
  · exact MonoidHom.mem_ker.mpr (h 3)

/-- The plus eta quotients as cusp forms on Γ_Δ(72). -/
noncomputable def plusPiece (i : Fin 5) : SX :=
  etaQuotientCuspFormGammaDelta 72 Da (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_one_on_delta i)

theorem plusPiece_ne_zero (i : Fin 5) (z : ℍ) : plusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 72 (plusExponent i) z.im_pos

theorem qExpansion_plusPiece (i : Fin 5) :
    UpperHalfPlane.qExpansion 1 (plusPiece i) = (plusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 72 (plusExponent i) _ (plus_order_infinity i)

/-- **The diamond δ = ⟨37⟩ acts on the plus forms by 1.** -/
theorem delta_plusPiece (i : Fin 5) : delta (plusPiece i) = (1 : ℂ) • plusPiece i := by
  apply resH_injective gamma1_le_row33
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d37
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d37 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 72) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 72 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 72 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i 4 d37 coe_d37]
  norm_num

/-! ### The minus family -/

theorem minus_weight :
    ∀ i : Fin 8, (∑ δ ∈ (72 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 8) :
    (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 8, (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, ((72 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 8) (d : ℕ), d ∈ (72 : ℕ).divisors → 0 < etaQuotientOrder 72 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 8) :=
  etaQuotientChar 72 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 8) (j : Fin 5),
      (∏ δ ∈ (72 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 23, 53, 1, 37] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1] j := by
  decide +kernel

private theorem minus_char_value (i : Fin 8) (j : Fin 5) (u : (ZMod 72)ˣ)
    (hu : (((![(-1 : ℤ), 23, 53, 1, 37] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
    (minusChar i u : ℂ) = ((![1, 1, 1, 1, -1] j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (minus_weight i) (minus_first_congruence i) (minus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (minus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (minusExponent i δ)

theorem minus_char_one_on_delta (i : Fin 8) : Da ≤ (minusChar i).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  have h (j : Fin 4) : minusChar i (generator j) = 1 := by
    apply Units.ext
    rw [minus_char_value i j.castSucc _ (coe_generator j), Units.val_one]
    fin_cases j <;> rfl
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (h 0)
  · exact MonoidHom.mem_ker.mpr (h 1)
  · exact MonoidHom.mem_ker.mpr (h 2)
  · exact MonoidHom.mem_ker.mpr (h 3)

/-- The minus eta quotients as cusp forms on Γ_Δ(72). -/
noncomputable def minusPiece (i : Fin 8) : SX :=
  etaQuotientCuspFormGammaDelta 72 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 8) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 72 (minusExponent i) z.im_pos

theorem qExpansion_minusPiece (i : Fin 8) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 72 (minusExponent i) _ (minus_order_infinity i)

/-- **The diamond δ = ⟨37⟩ acts on the minus forms by -1.** -/
theorem delta_minusPiece (i : Fin 8) : delta (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_row33
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d37
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d37 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 72) (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 72 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (-1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 72 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i 4 d37 coe_d37]
  norm_num

end Paper60.Table1Row33
