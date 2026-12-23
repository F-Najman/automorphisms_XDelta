import L82Forms128Euler
import Paper60.EtaQuotientForms
import Paper60.NearHurwitzWork.L128Genus
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The 17 level-128 eta quotients are cusp forms on Γ_Δ(128) (Worker 1)

Adapted from `Row48Hecke/FormsModular`. Δ = Da = Table 1 entry 39 = ⟨−1, 25, 127⟩. The nine plus
forms have trivial character, the eight minus forms (2/·); ⟨3⟩ and ⟨5⟩ act by +1 resp. −1. -/

namespace Paper60.Lemma82.Forms128

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 128)ˣ := Paper60.NearHurwitzWork.L128.D128

theorem gamma1_le_r128 : Gamma1 128 ≤ gammaDelta 128 Da := gamma1_le_gammaDelta 128 Da
theorem r128_le_gamma0 : gammaDelta 128 Da ≤ Gamma0 128 := gammaDelta_le_gamma0 128 Da

/-- Weight-two cusp forms on X_Δ(128). -/
abbrev SX := SH (gammaDelta 128 Da)

/-- ⟨3⟩ and ⟨5⟩ modulo 128. -/
def d3 : (ZMod 128)ˣ := ZMod.unitOfCoprime 3 (by decide)
def d5 : (ZMod 128)ˣ := ZMod.unitOfCoprime 5 (by decide)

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
    ∀ (j : Fin 6) (δ : ℕ), δ ∈ (128 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 25, 127, 1, 3, 5] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 128)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 39).unit₁, (NormalizerLean.Table1.entries 39).unit₂,
    (NormalizerLean.Table1.entries 39).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 25, 127, 1, 3, 5] (j.castSucc.castSucc) : ℤ) : ZMod 128)) =
      (generator j : ZMod 128) := by
  decide +kernel

theorem coe_d3 : (((![(-1 : ℤ), 25, 127, 1, 3, 5] 4 : ℤ) : ZMod 128)) = (d3 : ZMod 128) := by
  decide +kernel
theorem coe_d5 : (((![(-1 : ℤ), 25, 127, 1, 3, 5] 5 : ℤ) : ZMod 128)) = (d5 : ZMod 128) := by
  decide +kernel


/-! ### The plus family -/

theorem plus_weight :
    ∀ i : Fin 9, (∑ δ ∈ (128 : ℕ).divisors, plusExponent i δ) = 2 * 2 := by decide +kernel

theorem plus_first_congruence (i : Fin 9) :
    (24 : ℤ) ∣ ∑ δ ∈ (128 : ℕ).divisors, (δ : ℤ) * plusExponent i δ :=
  ⟨_, plus_order_infinity i⟩

theorem plus_second_congruence :
    ∀ i : Fin 9, (24 : ℤ) ∣ ∑ δ ∈ (128 : ℕ).divisors, ((128 / δ : ℕ) : ℤ) * plusExponent i δ := by
  decide +kernel

theorem plus_positive_orders :
    ∀ (i : Fin 9) (d : ℕ), d ∈ (128 : ℕ).divisors → 0 < etaQuotientOrder 128 (plusExponent i) d := by
  decide +kernel

/-- The plus character, as a unit-valued character. -/
noncomputable abbrev plusChar (i : Fin 9) :=
  etaQuotientChar 128 (plusExponent i) 2 (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)

private theorem plus_product_small :
    ∀ (i : Fin 9) (j : Fin 6),
      (∏ δ ∈ (128 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 25, 127, 1, 3, 5] j) ^ (plusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, 1, 1] j := by
  decide +kernel

theorem plus_char_value (i : Fin 9) (j : Fin 6) (u : (ZMod 128)ˣ)
    (hu : (((![(-1 : ℤ), 25, 127, 1, 3, 5] j : ℤ) : ZMod 128)) = (u : ZMod 128)) :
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

theorem plus_char_one_on_delta (i : Fin 9) : Da ≤ (plusChar i).ker := by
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

/-- The plus eta quotients as cusp forms on Γ_Δ(128). -/
noncomputable def plusPiece (i : Fin 9) : SX :=
  etaQuotientCuspFormGammaDelta 128 Da (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_one_on_delta i)

theorem plusPiece_ne_zero (i : Fin 9) (z : ℍ) : plusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 128 (plusExponent i) z.im_pos

theorem qExpansion_plusPiece (i : Fin 9) :
    UpperHalfPlane.qExpansion 1 (plusPiece i) = (plusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 128 (plusExponent i) _ (plus_order_infinity i)

/-- ⟨u⟩ (u ≡ 3 or 5, `j = 4, 5`) acts on the plus forms by 1. -/
theorem dia_plusPiece (i : Fin 9) (j : Fin 6) (u : (ZMod 128)ˣ)
    (hu : (((![(-1 : ℤ), 25, 127, 1, 3, 5] j : ℤ) : ZMod 128)) = (u : ZMod 128)) :
    diamondH gamma1_le_r128 r128_le_gamma0 u (plusPiece i) =
      (((![1, 1, 1, 1, 1, 1] j : ℤ) : ℂ)) • plusPiece i := by
  apply resH_injective gamma1_le_r128
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 128) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 128 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (((![1, 1, 1, 1, 1, 1] j : ℤ) : ℂ)) • (fun τ : ℍ ↦ etaQuotient 128 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i j u hu]

theorem d3_plusPiece (i : Fin 9) :
    diamondH gamma1_le_r128 r128_le_gamma0 d3 (plusPiece i) = (1 : ℂ) • plusPiece i := by
  rw [dia_plusPiece i 4 d3 coe_d3]; norm_num
theorem d5_plusPiece (i : Fin 9) :
    diamondH gamma1_le_r128 r128_le_gamma0 d5 (plusPiece i) = (1 : ℂ) • plusPiece i := by
  rw [dia_plusPiece i 5 d5 coe_d5]; norm_num

/-! ### The minus family -/

theorem minus_weight :
    ∀ i : Fin 8, (∑ δ ∈ (128 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 8) :
    (24 : ℤ) ∣ ∑ δ ∈ (128 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 8, (24 : ℤ) ∣ ∑ δ ∈ (128 : ℕ).divisors, ((128 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 8) (d : ℕ), d ∈ (128 : ℕ).divisors → 0 < etaQuotientOrder 128 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 8) :=
  etaQuotientChar 128 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 8) (j : Fin 6),
      (∏ δ ∈ (128 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 25, 127, 1, 3, 5] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1, -1] j := by
  decide +kernel

theorem minus_char_value (i : Fin 8) (j : Fin 6) (u : (ZMod 128)ˣ)
    (hu : (((![(-1 : ℤ), 25, 127, 1, 3, 5] j : ℤ) : ZMod 128)) = (u : ZMod 128)) :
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

theorem minus_char_one_on_delta (i : Fin 8) : Da ≤ (minusChar i).ker := by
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

/-- The minus eta quotients as cusp forms on Γ_Δ(128). -/
noncomputable def minusPiece (i : Fin 8) : SX :=
  etaQuotientCuspFormGammaDelta 128 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 8) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 128 (minusExponent i) z.im_pos

theorem qExpansion_minusPiece (i : Fin 8) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 128 (minusExponent i) _ (minus_order_infinity i)

/-- ⟨u⟩ (u ≡ 3 or 5, `j = 4, 5`) acts on the minus forms by -1. -/
theorem dia_minusPiece (i : Fin 8) (j : Fin 6) (u : (ZMod 128)ˣ)
    (hu : (((![(-1 : ℤ), 25, 127, 1, 3, 5] j : ℤ) : ZMod 128)) = (u : ZMod 128)) :
    diamondH gamma1_le_r128 r128_le_gamma0 u (minusPiece i) =
      (((![1, 1, 1, 1, -1, -1] j : ℤ) : ℂ)) • minusPiece i := by
  apply resH_injective gamma1_le_r128
  rw [resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 u b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 128) (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 128 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (((![1, 1, 1, 1, -1, -1] j : ℤ) : ℂ)) • (fun τ : ℍ ↦ etaQuotient 128 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i j u hu]

theorem d3_minusPiece (i : Fin 8) :
    diamondH gamma1_le_r128 r128_le_gamma0 d3 (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  rw [dia_minusPiece i 4 d3 coe_d3]; norm_num
theorem d5_minusPiece (i : Fin 8) :
    diamondH gamma1_le_r128 r128_le_gamma0 d5 (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  rw [dia_minusPiece i 5 d5 coe_d5]; norm_num

end Paper60.Lemma82.Forms128
