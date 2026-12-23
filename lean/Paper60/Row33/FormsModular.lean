import Paper60.Row33.FormsData
import Paper60.EtaQuotientForms
import Paper60.Row33.Covers
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The level 33 eta expressions are modular forms

The weight and order conditions are checked simultaneously for the fifteen
expressions. We evaluate each character on all four generators from the table.
The rational coefficient matrix then gives the five weight-six coordinates.
-/

namespace Paper60.Row33

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

theorem eta_weight :
    ∀ i : Fin 15, (∑ δ ∈ (33 : ℕ).divisors, etaExponent i δ) = 2 * 6 := by decide +kernel

theorem eta_first_congruence (i : Fin 15) :
    (24 : ℤ) ∣ ∑ δ ∈ (33 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 15, (24 : ℤ) ∣ ∑ δ ∈ (33 : ℕ).divisors, ((33 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_nonneg_orders :
    ∀ (i : Fin 15) (d : ℕ), d ∈ (33 : ℕ).divisors → 0 ≤ etaQuotientOrder 33 (etaExponent i) d := by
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
    ∀ (i : Fin 15) (j : Fin 4),
      (∏ δ ∈ (33 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 29, 1, 1] j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

private theorem eta_character_gcd_small :
    ∀ (j : Fin 4) (δ : ℕ), δ ∈ (33 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 29, 1, 1] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 33)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 11).unit₁, (NormalizerLean.Table1.entries 11).unit₂,
    (NormalizerLean.Table1.entries 11).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 29, 1, 1] j : ℤ) : ZMod 33)) = (generator j : ZMod 33) := by
  decide +kernel

private theorem eta_character_one_on_generator (i : Fin 15) (j : Fin 4) :
    etaQuotientChar 33 (etaExponent i) 6 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i) (generator j) = 1 := by
  apply Units.ext
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    (generator j) (coe_generator j), Units.val_one]
  rw [show (6 : ℤ) = 2 * 3 by decide, zpow_mul, zpow_ofNat, zpow_ofNat,
    sq_intCast_kroneckerSym_eq_one (by simp), one_pow, one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (eta_character_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (eta_character_gcd_small j δ hδ) (etaExponent i δ)

theorem eta_character_one_on_delta (i : Fin 15) :
    D ≤ (etaQuotientChar 33 (etaExponent i) 6 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i)).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 0)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 1)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 2)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 3)

/-- All fifteen eta quotients are holomorphic modular forms on the intermediate group. -/
noncomputable def etaPiece (i : Fin 15) :
    ModularForm G33 6 where
  toFun τ := etaQuotient 33 (etaExponent i) τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hA
    have hgχ := MonoidHom.mem_ker.mp (eta_character_one_on_delta i hg)
    have h := TauCeti.slash_mapGL_eq_smul_of_mem_functionCharSpace
      (etaQuotient_mem_functionCharSpace (eta_weight i) (eta_first_congruence i)
        (eta_second_congruence i)) g
    change etaQuotientChar 33 (etaExponent i) 6 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i) ((Gamma0Map 33).toHomUnits g) = 1 at hgχ
    simpa [hgχ] using h
  holo' := mdifferentiable_etaQuotient 33 _
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isBoundedAtImInfty_etaQuotient_slash_iff 33 _ (eta_weight i) γ).mpr
      ((forall_etaQuotientOrder_iff 33 _).mpr (eta_nonneg_orders i) _)

theorem qExpansion_etaPiece (i : Fin 15) :
    UpperHalfPlane.qExpansion 1 (etaPiece i) = (etaSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 33 (etaExponent i) _ (eta_order_infinity i)

/-- The numerators of the weight-two coordinates after clearing the common
denominator `η(τ)² η(3τ)² η(11τ)² η(33τ)²`. -/
noncomputable def etaForm (i : Fin 5) : ModularForm G33 6 :=
  (1584 : ℂ)⁻¹ • ∑ j, (etaMatrix i j : ℂ) • etaPiece j

theorem one_mem_eta_periods : (1 : ℝ) ∈ ((gammaDelta 33 D).map (mapGL ℝ)).strictPeriods := by
  apply Subgroup.mem_strictPeriods_iff.mpr
  apply Subgroup.map_mono (gamma1_le_gammaDelta 33 D)
  exact Subgroup.mem_strictPeriods_iff.mp (one_mem_strictPeriods_Gamma1_map 33)

end Paper60.Row33
