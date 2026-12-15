import Paper60.Row40.FormsData
import Paper60.EtaQuotientForms
import Paper60.NearHurwitzWork.Level40b
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The level 40 eta expressions are modular forms

We check the five eta quotients directly as weight-two cusp forms,
including the nebentypus on all four generators of Δ.
-/

namespace Paper60.Row40

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev D := NearHurwitzWork.L40b.D40b
abbrev Y := NearHurwitzWork.L40b.X40b
noncomputable abbrev G40 := (gammaDelta 40 D).map (mapGL ℝ)

theorem eta_weight :
    ∀ i : Fin 5, (∑ δ ∈ (40 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 5) :
    (24 : ℤ) ∣ ∑ δ ∈ (40 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 5, (24 : ℤ) ∣ ∑ δ ∈ (40 : ℕ).divisors, ((40 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 5) (d : ℕ), d ∈ (40 : ℕ).divisors → 0 < etaQuotientOrder 40 (etaExponent i) d := by
  decide +kernel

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

private theorem eta_character_product_small :
    ∀ (i : Fin 5) (j : Fin 4),
      (∏ δ ∈ (40 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 9, 21, 31] j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

private theorem eta_character_gcd_small :
    ∀ (j : Fin 4) (δ : ℕ), δ ∈ (40 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 9, 21, 31] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 40)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 17).unit₁, (NormalizerLean.Table1.entries 17).unit₂,
    (NormalizerLean.Table1.entries 17).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 9, 21, 31] j : ℤ) : ZMod 40)) = (generator j : ZMod 40) := by
  decide +kernel

private theorem eta_character_one_on_generator (i : Fin 5) (j : Fin 4) :
    etaQuotientChar 40 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i) (generator j) = 1 := by
  apply Units.ext
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    (generator j) (coe_generator j), Units.val_one]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (eta_character_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (eta_character_gcd_small j δ hδ) (etaExponent i δ)

theorem eta_character_one_on_delta (i : Fin 5) :
    D ≤ (etaQuotientChar 40 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i)).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 0)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 1)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 2)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 3)

noncomputable def etaPiece (i : Fin 5) : CuspForm G40 2 :=
  etaQuotientCuspFormGammaDelta 40 D (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i)
    (eta_character_one_on_delta i)

noncomputable def etaCuspForm (i : Fin 5) : CuspForm G40 2 :=
  ∑ j, (etaMatrix i j : ℂ) • etaPiece j

noncomputable def etaForm (i : Fin 5) : ModularForm G40 2 :=
  etaCuspForm i

noncomputable def denom : CuspForm G40 2 := etaPiece 1

theorem denom_ne_zero (z : ℍ) : denom z ≠ 0 :=
  etaQuotient_ne_zero 40 (etaExponent 1) z.im_pos

theorem etaCuspForm_one : etaCuspForm 1 = denom := by
  simp [etaCuspForm, etaMatrix, Fin.sum_univ_succ, denom]

theorem qExpansion_etaPiece (i : Fin 5) :
    UpperHalfPlane.qExpansion 1 (etaPiece i) = (etaSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 40 (etaExponent i) _ (eta_order_infinity i)

theorem one_mem_eta_periods : (1 : ℝ) ∈ ((gammaDelta 40 D).map (mapGL ℝ)).strictPeriods := by
  apply Subgroup.mem_strictPeriods_iff.mpr
  apply Subgroup.map_mono (gamma1_le_gammaDelta 40 D)
  exact Subgroup.mem_strictPeriods_iff.mp (one_mem_strictPeriods_Gamma1_map 40)

theorem denom_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 40 s : ℝ) ((denom : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (↑(if (40 : ℕ).gcd (s 1 0).natAbs ∈ ({4, 8, 20, 40} : Finset ℕ) then 2 else 1 : ℕ) : ℕ∞) := by
  apply etaQuotient_slash_qExpansion_order 40 (etaExponent 1) (eta_weight 1) s
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 40,
      ((40 / (40 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 40 (etaExponent 1) ((40 : ℕ).gcd a.val) =
      if (40 : ℕ).gcd a.val ∈ ({4, 8, 20, 40} : Finset ℕ) then 2 else 1 := by decide +kernel
  have hg : (40 : ℕ).gcd c = (40 : ℕ).gcd (c % 40) := by
    exact (Nat.gcd_rec 40 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (40 : ℕ).gcd (c ^ 2) = (40 : ℕ).gcd ((c % 40) ^ 2) := by
    rw [Nat.gcd_rec 40 (c ^ 2), Nat.gcd_rec 40 ((c % 40) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((40 / (40 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 40 (etaExponent 1) ((40 : ℕ).gcd c) =
      ((if (40 : ℕ).gcd c ∈ ({4, 8, 20, 40} : Finset ℕ) then 2 else 1 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact check ⟨c % 40, Nat.mod_lt _ (by decide)⟩

end Paper60.Row40
