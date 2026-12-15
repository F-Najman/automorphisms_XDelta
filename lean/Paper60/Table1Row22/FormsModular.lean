import Paper60.Table1Row22.FormsData
import Paper60.EtaQuotientForms
import Paper60.Table1Row22.Genus
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The 7 level-48 eta quotients are cusp forms on Γ_Δ(48), Table 1 row 22

We check the three `plus` and four `minus` eta quotients of `level48b.py` directly as weight-two
cusp forms on Γ_Δ(48), with their nebentypus trivial on the generators −1, 25, 17, 31 of Δ. The
relative diamond δ = ⟨13⟩ acts by +1 on the plus forms and by −1 on the minus forms.
-/

namespace Paper60.Table1Row22

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 48)ˣ := Paper60.Table1Row22.L48.Da

theorem gamma1_le_row22 : Gamma1 48 ≤ gammaDelta 48 Da := gamma1_le_gammaDelta 48 Da
theorem row22_le_gamma0 : gammaDelta 48 Da ≤ Gamma0 48 := gammaDelta_le_gamma0 48 Da

/-- Weight-two cusp forms on X_Δ(48). -/
abbrev SX := SH (gammaDelta 48 Da)

/-- The relative diamond class of 13 modulo 48. -/
def d13 : (ZMod 48)ˣ := ZMod.unitOfCoprime 13 (by decide)

/-- The relative diamond δ = ⟨13⟩ on S₂(Γ_Δ(48)). -/
noncomputable def delta : Module.End ℂ SX := diamondH gamma1_le_row22 row22_le_gamma0 d13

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
    ∀ (j : Fin 5) (δ : ℕ), δ ∈ (48 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 25, 17, 31, 13] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 48)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 22).unit₁, (NormalizerLean.Table1.entries 22).unit₂,
    (NormalizerLean.Table1.entries 22).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 25, 17, 31, 13] j.castSucc : ℤ) : ZMod 48)) =
      (generator j : ZMod 48) := by
  decide +kernel

private theorem coe_d13 : (((![(-1 : ℤ), 25, 17, 31, 13] 4 : ℤ) : ZMod 48)) = (d13 : ZMod 48) := by
  decide +kernel


/-! ### The plus family -/

theorem plus_weight :
    ∀ i : Fin 3, (∑ δ ∈ (48 : ℕ).divisors, plusExponent i δ) = 2 * 2 := by decide +kernel

theorem plus_first_congruence (i : Fin 3) :
    (24 : ℤ) ∣ ∑ δ ∈ (48 : ℕ).divisors, (δ : ℤ) * plusExponent i δ :=
  ⟨_, plus_order_infinity i⟩

theorem plus_second_congruence :
    ∀ i : Fin 3, (24 : ℤ) ∣ ∑ δ ∈ (48 : ℕ).divisors, ((48 / δ : ℕ) : ℤ) * plusExponent i δ := by
  decide +kernel

theorem plus_positive_orders :
    ∀ (i : Fin 3) (d : ℕ), d ∈ (48 : ℕ).divisors → 0 < etaQuotientOrder 48 (plusExponent i) d := by
  decide +kernel

/-- The plus character, as a unit-valued character. -/
noncomputable abbrev plusChar (i : Fin 3) :=
  etaQuotientChar 48 (plusExponent i) 2 (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)

private theorem plus_product_small :
    ∀ (i : Fin 3) (j : Fin 5),
      (∏ δ ∈ (48 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 25, 17, 31, 13] j) ^ (plusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, 1] j := by
  decide +kernel

private theorem plus_char_value (i : Fin 3) (j : Fin 5) (u : (ZMod 48)ˣ)
    (hu : (((![(-1 : ℤ), 25, 17, 31, 13] j : ℤ) : ZMod 48)) = (u : ZMod 48)) :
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

theorem plus_char_one_on_delta (i : Fin 3) : Da ≤ (plusChar i).ker := by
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

/-- The plus eta quotients as cusp forms on Γ_Δ(48). -/
noncomputable def plusPiece (i : Fin 3) : SX :=
  etaQuotientCuspFormGammaDelta 48 Da (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_one_on_delta i)

theorem plusPiece_ne_zero (i : Fin 3) (z : ℍ) : plusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 48 (plusExponent i) z.im_pos

theorem qExpansion_plusPiece (i : Fin 3) :
    UpperHalfPlane.qExpansion 1 (plusPiece i) = (plusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 48 (plusExponent i) _ (plus_order_infinity i)

/-- **The diamond δ = ⟨13⟩ acts on the plus forms by 1.** -/
theorem delta_plusPiece (i : Fin 3) : delta (plusPiece i) = (1 : ℂ) • plusPiece i := by
  apply resH_injective gamma1_le_row22
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d13
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d13 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 48) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 48 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 48 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i 4 d13 coe_d13]
  norm_num

/-! ### The minus family -/

theorem minus_weight :
    ∀ i : Fin 4, (∑ δ ∈ (48 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 4) :
    (24 : ℤ) ∣ ∑ δ ∈ (48 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 4, (24 : ℤ) ∣ ∑ δ ∈ (48 : ℕ).divisors, ((48 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 4) (d : ℕ), d ∈ (48 : ℕ).divisors → 0 < etaQuotientOrder 48 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 4) :=
  etaQuotientChar 48 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 4) (j : Fin 5),
      (∏ δ ∈ (48 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 25, 17, 31, 13] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1] j := by
  decide +kernel

private theorem minus_char_value (i : Fin 4) (j : Fin 5) (u : (ZMod 48)ˣ)
    (hu : (((![(-1 : ℤ), 25, 17, 31, 13] j : ℤ) : ZMod 48)) = (u : ZMod 48)) :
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

theorem minus_char_one_on_delta (i : Fin 4) : Da ≤ (minusChar i).ker := by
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

/-- The minus eta quotients as cusp forms on Γ_Δ(48). -/
noncomputable def minusPiece (i : Fin 4) : SX :=
  etaQuotientCuspFormGammaDelta 48 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 4) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 48 (minusExponent i) z.im_pos

theorem qExpansion_minusPiece (i : Fin 4) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 48 (minusExponent i) _ (minus_order_infinity i)

/-- **The diamond δ = ⟨13⟩ acts on the minus forms by -1.** -/
theorem delta_minusPiece (i : Fin 4) : delta (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_row22
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d13
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d13 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 48) (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 48 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (-1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 48 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i 4 d13 coe_d13]
  norm_num

end Paper60.Table1Row22
