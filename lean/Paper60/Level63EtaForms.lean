import Paper60.EtaQuotientForms
import Paper60.TableOneSubgroup

/-!
# Seven eta-quotient cusp forms on the genus-nine curve at level 63

The rows are indexed by the exponents at the divisors 1, 3, 7, 9, 21 and 63.
All order, weight, congruence and character checks use exact arithmetic.
-/

namespace Paper60.Level63

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm
open scoped BigOperators MatrixGroups ModularForm

/-- The seven exponent vectors, with coordinates ordered by increasing divisor of 63. -/
def etaExponent (i : Fin 7) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![-1, 0, 1, 0, 0, 0, 3] i
  | 3 => ![4, 2, 0, 1, 0, 1, 0] i
  | 7 => ![1, 0, -1, 0, 0, 3, 0] i
  | 9 => ![-1, 0, 1, 0, 3, 0, 0] i
  | 21 => ![0, 2, 4, 0, 1, 0, 1] i
  | 63 => ![1, 0, -1, 3, 0, 0, 0] i
  | _ => 0

private theorem eta_weight :
    ∀ i : Fin 7, (∑ δ ∈ (63 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

private theorem eta_first_congruence :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (63 : ℕ).divisors, (δ : ℤ) * etaExponent i δ := by
  decide +kernel

private theorem eta_second_congruence :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (63 : ℕ).divisors, ((63 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

private theorem eta_positive_orders :
    ∀ (i : Fin 7) (d : ℕ), d ∈ (63 : ℕ).divisors → 0 < etaQuotientOrder 63 (etaExponent i) d := by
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
    ∀ (i : Fin 7) (j : Fin 3),
      (∏ δ ∈ (63 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 59, 37] j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

private theorem eta_character_gcd_small :
    ∀ (j : Fin 3) (δ : ℕ), δ ∈ (63 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 59, 37] j) = 1 := by
  decide +kernel

private def generator (j : Fin 3) : (ZMod 63)ˣ := ![-1, TableOne.unit59, TableOne.unit37] j

private theorem coe_generator :
    ∀ j : Fin 3, (((![(-1 : ℤ), 59, 37] j : ℤ) : ZMod 63)) = (generator j : ZMod 63) := by
  decide +kernel

private theorem eta_character_one_on_generator (i : Fin 7) (j : Fin 3) :
    etaQuotientChar 63 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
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

private theorem eta_character_one_on_delta (i : Fin 7) :
    delta63 ≤ (etaQuotientChar 63 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i)).ker := by
  rw [TableOne.delta63_eq_table1, Subgroup.zpowers_one_eq_bot, sup_bot_eq]
  refine sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 0)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 1)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 2)

/-- The seven eta quotients as actual weight-two cusp forms on the exceptional curve. -/
noncomputable def etaCuspForm (i : Fin 7) :
    CuspForm ((gammaDelta 63 delta63).map (mapGL ℝ)) 2 :=
  etaQuotientCuspFormGammaDelta 63 delta63 (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i)
    (eta_character_one_on_delta i)

@[simp]
theorem coe_etaCuspForm (i : Fin 7) :
    ⇑(etaCuspForm i) = fun τ : UpperHalfPlane ↦ etaQuotient 63 (etaExponent i) τ := rfl

/-- Orders of the seven eta quotients at the cusp infinity in the parameter `q`. -/
def etaOrderAtInfinity (i : Fin 7) : ℕ := ![3, 2, 1, 8, 2, 1, 1] i

private theorem eta_order_zero :
    ∀ i : Fin 7, etaQuotientOrder 63 (etaExponent i) 0 = etaOrderAtInfinity i := by
  decide +kernel

/-- The arithmetic orders are the exact orders of the analytic (q)-expansions. -/
theorem etaCuspForm_qExpansion_order (i : Fin 7) :
    (UpperHalfPlane.qExpansion 1 (etaCuspForm i : UpperHalfPlane → ℂ)).order =
      etaOrderAtInfinity i := by
  have hn : (cuspWidthGamma0 63 (1 : SL(2, ℤ)) : ℚ) *
      etaQuotientOrder 63 (etaExponent i) ((1 : SL(2, ℤ)) 1 0) = etaOrderAtInfinity i := by
    simpa [cuspWidthGamma0_one, Matrix.one_apply] using eta_order_zero i
  have h := etaQuotient_slash_qExpansion_order 63 (etaExponent i) (eta_weight i) 1 hn
  simpa [cuspWidthGamma0_one] using h

end Paper60.Level63
