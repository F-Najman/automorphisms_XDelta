import Paper60.OpusFour.Row29.FormsData
import Paper60.EtaQuotientForms
import Paper60.X0Batch.Ramified60
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The 15 level-60 eta quotients are cusp forms on Γ_Δ(60), Table 1 row 29

Port of `Table1Row21/FormsModular.lean`. We check the seven `plus` and eight `minus` eta quotients
of `certificates/opusfour/level60.py` directly as weight-two cusp forms on Γ_Δ(60),
Δ = ⟨−1, 43, 11⟩, with their nebentypus trivial on the generators −1, 43, 11, 1 of Δ. The relative
diamond δ = ⟨13⟩ acts by +1 on the plus forms and by −1 on the minus forms.
-/

namespace Paper60.OpusFour.Row29

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 60)ˣ := Paper60.X0Batch.Ramified60.Da

theorem gamma1_le_row29 : Gamma1 60 ≤ gammaDelta 60 Da := gamma1_le_gammaDelta 60 Da
theorem row29_le_gamma0 : gammaDelta 60 Da ≤ Gamma0 60 := gammaDelta_le_gamma0 60 Da

/-- Weight-two cusp forms on X_Δ(60). -/
abbrev SX := SH (gammaDelta 60 Da)

/-- The relative diamond class of 13 modulo 60. -/
def d13 : (ZMod 60)ˣ := ZMod.unitOfCoprime 13 (by decide)

/-- The relative diamond δ = ⟨13⟩ on S₂(Γ_Δ(60)). -/
noncomputable def delta : Module.End ℂ SX := diamondH gamma1_le_row29 row29_le_gamma0 d13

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
    ∀ (j : Fin 5) (δ : ℕ), δ ∈ (60 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 43, 11, 1, 13] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 60)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 29).unit₁, (NormalizerLean.Table1.entries 29).unit₂,
    (NormalizerLean.Table1.entries 29).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 43, 11, 1, 13] j.castSucc : ℤ) : ZMod 60)) =
      (generator j : ZMod 60) := by
  decide +kernel

private theorem coe_d13 : (((![(-1 : ℤ), 43, 11, 1, 13] 4 : ℤ) : ZMod 60)) = (d13 : ZMod 60) := by
  decide +kernel


/-! ### The plus family -/

theorem plus_weight :
    ∀ i : Fin 7, (∑ δ ∈ (60 : ℕ).divisors, plusExponent i δ) = 2 * 2 := by decide +kernel

theorem plus_first_congruence (i : Fin 7) :
    (24 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * plusExponent i δ :=
  ⟨_, plus_order_infinity i⟩

theorem plus_second_congruence :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, ((60 / δ : ℕ) : ℤ) * plusExponent i δ := by
  decide +kernel

theorem plus_positive_orders :
    ∀ (i : Fin 7) (d : ℕ), d ∈ (60 : ℕ).divisors → 0 < etaQuotientOrder 60 (plusExponent i) d := by
  decide +kernel

/-- The plus character, as a unit-valued character. -/
noncomputable abbrev plusChar (i : Fin 7) :=
  etaQuotientChar 60 (plusExponent i) 2 (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)

private theorem plus_product_small :
    ∀ (i : Fin 7) (j : Fin 5),
      (∏ δ ∈ (60 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 43, 11, 1, 13] j) ^ (plusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, 1] j := by
  decide +kernel

private theorem plus_char_value (i : Fin 7) (j : Fin 5) (u : (ZMod 60)ˣ)
    (hu : (((![(-1 : ℤ), 43, 11, 1, 13] j : ℤ) : ZMod 60)) = (u : ZMod 60)) :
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

theorem plus_char_one_on_delta (i : Fin 7) : Da ≤ (plusChar i).ker := by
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

/-- The plus eta quotients as cusp forms on Γ_Δ(60). -/
noncomputable def plusPiece (i : Fin 7) : SX :=
  etaQuotientCuspFormGammaDelta 60 Da (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_one_on_delta i)

theorem plusPiece_ne_zero (i : Fin 7) (z : ℍ) : plusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 60 (plusExponent i) z.im_pos

theorem qExpansion_plusPiece (i : Fin 7) :
    UpperHalfPlane.qExpansion 1 (plusPiece i) = (plusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 60 (plusExponent i) _ (plus_order_infinity i)

/-- **The diamond δ = ⟨13⟩ acts on the plus forms by 1.** -/
theorem delta_plusPiece (i : Fin 7) : delta (plusPiece i) = (1 : ℂ) • plusPiece i := by
  apply resH_injective gamma1_le_row29
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d13
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d13 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 60) (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 60 (plusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 60 (plusExponent i) τ)
  rw [hs, hb, plus_char_value i 4 d13 coe_d13]
  norm_num

/-! ### The minus family -/

theorem minus_weight :
    ∀ i : Fin 8, (∑ δ ∈ (60 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 8) :
    (24 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 8, (24 : ℤ) ∣ ∑ δ ∈ (60 : ℕ).divisors, ((60 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 8) (d : ℕ), d ∈ (60 : ℕ).divisors → 0 < etaQuotientOrder 60 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 8) :=
  etaQuotientChar 60 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 8) (j : Fin 5),
      (∏ δ ∈ (60 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 43, 11, 1, 13] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1] j := by
  decide +kernel

private theorem minus_char_value (i : Fin 8) (j : Fin 5) (u : (ZMod 60)ˣ)
    (hu : (((![(-1 : ℤ), 43, 11, 1, 13] j : ℤ) : ZMod 60)) = (u : ZMod 60)) :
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

/-- The minus eta quotients as cusp forms on Γ_Δ(60). -/
noncomputable def minusPiece (i : Fin 8) : SX :=
  etaQuotientCuspFormGammaDelta 60 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 8) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 60 (minusExponent i) z.im_pos

theorem qExpansion_minusPiece (i : Fin 8) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 60 (minusExponent i) _ (minus_order_infinity i)

/-- **The diamond δ = ⟨13⟩ acts on the minus forms by -1.** -/
theorem delta_minusPiece (i : Fin 8) : delta (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_row29
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d13
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d13 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 60) (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 60 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (-1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 60 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i 4 d13 coe_d13]
  norm_num

end Paper60.OpusFour.Row29

#print axioms Paper60.OpusFour.Row29.delta_plusPiece
#print axioms Paper60.OpusFour.Row29.delta_minusPiece
