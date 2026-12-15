import Paper60.Row72Hecke.FormsData
import Paper60.EtaQuotientForms
import Paper60.Row72Hecke.Genus
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The 25 level-72 eta quotients are cusp forms on Γ_Δ(72)

We check the nine `plus` and sixteen `minus` eta quotients of `level72.py` directly as
weight-two cusp forms on Γ_Δ(72), with their nebentypus trivial on the generators −1, 47, 1, 1 of
Δ. The relative diamond δ = ⟨37⟩ acts by +1 on the plus forms and by −1 on the minus forms.
-/

namespace Paper60.Row72Hecke

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 72)ˣ := L72a.Da

theorem gamma1_le_row34 : Gamma1 72 ≤ gammaDelta 72 Da := gamma1_le_gammaDelta 72 Da
theorem row34_le_gamma0 : gammaDelta 72 Da ≤ Gamma0 72 := gammaDelta_le_gamma0 72 Da

/-- Weight-two cusp forms on X_Δ(72). -/
abbrev SX := SH (gammaDelta 72 Da)

/-- The relative diamond class of 37 modulo 72. -/
def d37 : (ZMod 72)ˣ := ZMod.unitOfCoprime 37 (by decide)

/-- The relative diamond δ = ⟨37⟩ on S₂(Γ_Δ(72)). -/
noncomputable def delta : Module.End ℂ SX := diamondH gamma1_le_row34 row34_le_gamma0 d37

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
      (δ : ℤ).gcd (![(-1 : ℤ), 47, 1, 1, 37] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 72)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 34).unit₁, (NormalizerLean.Table1.entries 34).unit₂,
    (NormalizerLean.Table1.entries 34).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 47, 1, 1, 37] j.castSucc : ℤ) : ZMod 72)) =
      (generator j : ZMod 72) := by
  decide +kernel

private theorem coe_d37 : (((![(-1 : ℤ), 47, 1, 1, 37] 4 : ℤ) : ZMod 72)) = (d37 : ZMod 72) := by
  decide +kernel


/-! ### The plus family -/

theorem plus_weight :
    ∀ i : Fin 9, (∑ δ ∈ (72 : ℕ).divisors, plusExponent i δ) = 2 * 2 := by decide +kernel

theorem plus_first_congruence (i : Fin 9) :
    (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, (δ : ℤ) * plusExponent i δ :=
  ⟨_, plus_order_infinity i⟩

theorem plus_second_congruence :
    ∀ i : Fin 9, (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, ((72 / δ : ℕ) : ℤ) * plusExponent i δ := by
  decide +kernel

theorem plus_positive_orders :
    ∀ (i : Fin 9) (d : ℕ), d ∈ (72 : ℕ).divisors → 0 < etaQuotientOrder 72 (plusExponent i) d := by
  decide +kernel

/-- The plus character, as a unit-valued character. -/
noncomputable abbrev plusChar (i : Fin 9) :=
  etaQuotientChar 72 (plusExponent i) 2 (plus_weight i) (plus_first_congruence i)
    (plus_second_congruence i)

private theorem plus_product_small :
    ∀ (i : Fin 9) (j : Fin 5),
      (∏ δ ∈ (72 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 47, 1, 1, 37] j) ^ (plusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, 1] j := by
  decide +kernel

private theorem plus_char_value (i : Fin 9) (j : Fin 5) (u : (ZMod 72)ˣ)
    (hu : (((![(-1 : ℤ), 47, 1, 1, 37] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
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

theorem plus_char_one_on_delta (i : Fin 9) : Da ≤ (plusChar i).ker := by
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
noncomputable def plusPiece (i : Fin 9) : SX :=
  etaQuotientCuspFormGammaDelta 72 Da (plusExponent i) 2 (plus_weight i)
    (plus_first_congruence i) (plus_second_congruence i) (plus_positive_orders i)
    (plus_char_one_on_delta i)

theorem plusPiece_ne_zero (i : Fin 9) (z : ℍ) : plusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 72 (plusExponent i) z.im_pos

theorem qExpansion_plusPiece (i : Fin 9) :
    UpperHalfPlane.qExpansion 1 (plusPiece i) = (plusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 72 (plusExponent i) _ (plus_order_infinity i)

/-- **The diamond δ = ⟨37⟩ acts on the plus forms by 1.** -/
theorem delta_plusPiece (i : Fin 9) : delta (plusPiece i) = (1 : ℂ) • plusPiece i := by
  apply resH_injective gamma1_le_row34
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
    ∀ i : Fin 16, (∑ δ ∈ (72 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 16) :
    (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 16, (24 : ℤ) ∣ ∑ δ ∈ (72 : ℕ).divisors, ((72 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 16) (d : ℕ), d ∈ (72 : ℕ).divisors → 0 < etaQuotientOrder 72 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 16) :=
  etaQuotientChar 72 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 16) (j : Fin 5),
      (∏ δ ∈ (72 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 47, 1, 1, 37] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1] j := by
  decide +kernel

private theorem minus_char_value (i : Fin 16) (j : Fin 5) (u : (ZMod 72)ˣ)
    (hu : (((![(-1 : ℤ), 47, 1, 1, 37] j : ℤ) : ZMod 72)) = (u : ZMod 72)) :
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

theorem minus_char_one_on_delta (i : Fin 16) : Da ≤ (minusChar i).ker := by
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
noncomputable def minusPiece (i : Fin 16) : SX :=
  etaQuotientCuspFormGammaDelta 72 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 16) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 72 (minusExponent i) z.im_pos

theorem qExpansion_minusPiece (i : Fin 16) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 72 (minusExponent i) _ (minus_order_infinity i)

/-- **The diamond δ = ⟨37⟩ acts on the minus forms by -1.** -/
theorem delta_minusPiece (i : Fin 16) : delta (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_row34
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

end Paper60.Row72Hecke
