import L82Forms144Euler
import Paper60.EtaQuotientForms
import Paper60.NearHurwitzWork.L144Genus
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The 25 level-144 eta quotients are cusp forms on Γ_Δ(144) (Worker 2)

Adapted from Worker 1's `L82Forms144Modular` (itself from `Row48Hecke/FormsModular`). Δ = Da = Table 1
entry 40 = ⟨−1, 11, 71⟩. The thirteen plus forms have trivial character, the twelve minus forms
(12/·); ⟨5⟩ and ⟨19⟩ act by +1 resp. −1. -/

namespace Paper60.Lemma82.Forms144

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 144)ˣ := Paper60.NearHurwitzWork.L144.D144

theorem gamma1_le_r144 : Gamma1 144 ≤ gammaDelta 144 Da := gamma1_le_gammaDelta 144 Da
theorem r144_le_gamma0 : gammaDelta 144 Da ≤ Gamma0 144 := gammaDelta_le_gamma0 144 Da

/-- Weight-two cusp forms on X_Δ(144). -/
abbrev SX := SH (gammaDelta 144 Da)

/-- ⟨5⟩ and ⟨19⟩ modulo 144. -/
def d5 : (ZMod 144)ˣ := ZMod.unitOfCoprime 5 (by decide)
def d19 : (ZMod 144)ˣ := ZMod.unitOfCoprime 19 (by decide)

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
    ∀ (j : Fin 6) (δ : ℕ), δ ∈ (144 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 11, 71, 1, 5, 19] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 144)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 40).unit₁, (NormalizerLean.Table1.entries 40).unit₂,
    (NormalizerLean.Table1.entries 40).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 11, 71, 1, 5, 19] (j.castSucc.castSucc) : ℤ) : ZMod 144)) =
      (generator j : ZMod 144) := by
  decide +kernel

theorem coe_d5 : (((![(-1 : ℤ), 11, 71, 1, 5, 19] 4 : ℤ) : ZMod 144)) = (d5 : ZMod 144) := by
  decide +kernel
theorem coe_d19 : (((![(-1 : ℤ), 11, 71, 1, 5, 19] 5 : ℤ) : ZMod 144)) = (d19 : ZMod 144) := by
  decide +kernel


/-! ### The plus family -/

theorem plus_weight :
    ∀ i : Fin 13, (∑ δ ∈ (144 : ℕ).divisors, plusExponent i δ) = 2 * 2 := by decide +kernel

theorem plus_first_congruence (i : Fin 13) :
    (24 : ℤ) ∣ ∑ δ ∈ (144 : ℕ).divisors, (δ : ℤ) * plusExponent i δ :=
  ⟨_, plus_order_infinity i⟩

theorem plus_second_congruence :
    ∀ i : Fin 13, (24 : ℤ) ∣ ∑ δ ∈ (144 : ℕ).divisors, ((144 / δ : ℕ) : ℤ) * plusExponent i δ := by
  decide +kernel

theorem plus_positive_orders :
    ∀ (i : Fin 13) (d : ℕ), d ∈ (144 : ℕ).divisors → 0 < etaQuotientOrder 144 (plusExponent i) d := by
  decide +kernel

/-- The plus character, as a unit-valued character. -/
noncomputable abbrev plusChar (i : Fin 13) :=
  etaQuotientChar 144 (plusExponent i) 2 (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)

private theorem plus_product_small :
    ∀ (i : Fin 13) (j : Fin 6),
      (∏ δ ∈ (144 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 11, 71, 1, 5, 19] j) ^ (plusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, 1, 1] j := by
  decide +kernel

theorem plus_char_value (i : Fin 13) (j : Fin 6) (u : (ZMod 144)ˣ)
    (hu : (((![(-1 : ℤ), 11, 71, 1, 5, 19] j : ℤ) : ZMod 144)) = (u : ZMod 144)) :
    (plusChar i u : ℂ) = ((![1, 1, 1, 1, 1, 1] j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (plus_weight i) (plus_first_congruence i) (plus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (plus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (plusExponent i δ)

theorem plus_char_one_on_delta (i : Fin 13) : Da ≤ (plusChar i).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  have h (j : Fin 4) : plusChar i (generator j) = 1 := by
    apply Units.ext
    rw [plus_char_value i j.castSucc.castSucc _ (coe_generator j), Units.val_one]
    fin_cases j <;> rfl
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (h 0)
  · exact MonoidHom.mem_ker.mpr (h 1)
  · exact MonoidHom.mem_ker.mpr (h 2)
  · exact MonoidHom.mem_ker.mpr (h 3)

/-- The plus eta quotients as cusp forms on Γ_Δ(144). -/
noncomputable def plusPiece (i : Fin 13) : SX :=
  etaQuotientCuspFormGammaDelta 144 Da (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_one_on_delta i)

theorem plusPiece_ne_zero (i : Fin 13) (z : ℍ) : plusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 144 (plusExponent i) z.im_pos

theorem qExpansion_plusPiece (i : Fin 13) :
    UpperHalfPlane.qExpansion 1 (plusPiece i) = (plusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 144 (plusExponent i) _ (plus_order_infinity i)

/-- ⟨u⟩ (u ≡ 5 or 19, `j = 4, 5`) acts on the plus forms by 1. -/
theorem dia_plusPiece (i : Fin 13) (j : Fin 6) (u : (ZMod 144)ˣ)
    (hu : (((![(-1 : ℤ), 11, 71, 1, 5, 19] j : ℤ) : ZMod 144)) = (u : ZMod 144)) :
    diamondH gamma1_le_r144 r144_le_gamma0 u (plusPiece i) =
      (((![1, 1, 1, 1, 1, 1] j : ℤ) : ℂ)) • plusPiece i := by
  apply resH_injective gamma1_le_r144
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 144) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 144 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (((![1, 1, 1, 1, 1, 1] j : ℤ) : ℂ)) • (fun τ : ℍ ↦ etaQuotient 144 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i j u hu]

theorem d5_plusPiece (i : Fin 13) :
    diamondH gamma1_le_r144 r144_le_gamma0 d5 (plusPiece i) = (1 : ℂ) • plusPiece i := by
  rw [dia_plusPiece i 4 d5 coe_d5]; norm_num
theorem d19_plusPiece (i : Fin 13) :
    diamondH gamma1_le_r144 r144_le_gamma0 d19 (plusPiece i) = (1 : ℂ) • plusPiece i := by
  rw [dia_plusPiece i 5 d19 coe_d19]; norm_num

/-! ### The minus family -/

theorem minus_weight :
    ∀ i : Fin 12, (∑ δ ∈ (144 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 12) :
    (24 : ℤ) ∣ ∑ δ ∈ (144 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 12, (24 : ℤ) ∣ ∑ δ ∈ (144 : ℕ).divisors, ((144 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 12) (d : ℕ), d ∈ (144 : ℕ).divisors → 0 < etaQuotientOrder 144 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 12) :=
  etaQuotientChar 144 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 12) (j : Fin 6),
      (∏ δ ∈ (144 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 11, 71, 1, 5, 19] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1, -1] j := by
  decide +kernel

theorem minus_char_value (i : Fin 12) (j : Fin 6) (u : (ZMod 144)ˣ)
    (hu : (((![(-1 : ℤ), 11, 71, 1, 5, 19] j : ℤ) : ZMod 144)) = (u : ZMod 144)) :
    (minusChar i u : ℂ) = ((![1, 1, 1, 1, -1, -1] j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (minus_weight i) (minus_first_congruence i) (minus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (minus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (minusExponent i δ)

theorem minus_char_one_on_delta (i : Fin 12) : Da ≤ (minusChar i).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  have h (j : Fin 4) : minusChar i (generator j) = 1 := by
    apply Units.ext
    rw [minus_char_value i j.castSucc.castSucc _ (coe_generator j), Units.val_one]
    fin_cases j <;> rfl
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (h 0)
  · exact MonoidHom.mem_ker.mpr (h 1)
  · exact MonoidHom.mem_ker.mpr (h 2)
  · exact MonoidHom.mem_ker.mpr (h 3)

/-- The minus eta quotients as cusp forms on Γ_Δ(144). -/
noncomputable def minusPiece (i : Fin 12) : SX :=
  etaQuotientCuspFormGammaDelta 144 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 12) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 144 (minusExponent i) z.im_pos

theorem qExpansion_minusPiece (i : Fin 12) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 144 (minusExponent i) _ (minus_order_infinity i)

/-- ⟨u⟩ (u ≡ 5 or 19, `j = 4, 5`) acts on the minus forms by -1. -/
theorem dia_minusPiece (i : Fin 12) (j : Fin 6) (u : (ZMod 144)ˣ)
    (hu : (((![(-1 : ℤ), 11, 71, 1, 5, 19] j : ℤ) : ZMod 144)) = (u : ZMod 144)) :
    diamondH gamma1_le_r144 r144_le_gamma0 u (minusPiece i) =
      (((![1, 1, 1, 1, -1, -1] j : ℤ) : ℂ)) • minusPiece i := by
  apply resH_injective gamma1_le_r144
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 144) (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 144 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (((![1, 1, 1, 1, -1, -1] j : ℤ) : ℂ)) • (fun τ : ℍ ↦ etaQuotient 144 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i j u hu]

theorem d5_minusPiece (i : Fin 12) :
    diamondH gamma1_le_r144 r144_le_gamma0 d5 (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  rw [dia_minusPiece i 4 d5 coe_d5]; norm_num
theorem d19_minusPiece (i : Fin 12) :
    diamondH gamma1_le_r144 r144_le_gamma0 d19 (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  rw [dia_minusPiece i 5 d19 coe_d19]; norm_num

end Paper60.Lemma82.Forms144
