import Paper60.Row30.FormsData
import Paper60.EtaQuotientForms
import Paper60.SectionEight.ThirtyCovers
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # The level 30 eta expressions are modular forms

The weight and order conditions are checked simultaneously for the seven
expressions. We evaluate each character on all four generators from the table.
The two differences use subtraction in the resulting space of modular forms.
-/

namespace Paper60.Row30

open SectionEight.ThirtyCovers CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

theorem eta_weight :
    ∀ i : Fin 7, (∑ δ ∈ (30 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 7) :
    (24 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_nonneg_orders :
    ∀ (i : Fin 7) (d : ℕ), d ∈ (30 : ℕ).divisors → 0 ≤ etaQuotientOrder 30 (etaExponent i) d := by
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
    ∀ (i : Fin 7) (j : Fin 4),
      (∏ δ ∈ (30 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 19, 11, 1] j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

private theorem eta_character_gcd_small :
    ∀ (j : Fin 4) (δ : ℕ), δ ∈ (30 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 19, 11, 1] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 30)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 8).unit₁, (NormalizerLean.Table1.entries 8).unit₂,
    (NormalizerLean.Table1.entries 8).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 19, 11, 1] j : ℤ) : ZMod 30)) = (generator j : ZMod 30) := by
  decide +kernel

private theorem eta_character_one_on_generator (i : Fin 7) (j : Fin 4) :
    etaQuotientChar 30 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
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

theorem eta_character_one_on_delta (i : Fin 7) :
    D ≤ (etaQuotientChar 30 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i)).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 0)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 1)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 2)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 3)

/-- All seven eta quotients are holomorphic modular forms on the intermediate group. -/
noncomputable def etaPiece (i : Fin 7) :
    ModularForm ((gammaDelta 30 D).map (mapGL ℝ)) 2 where
  toFun τ := etaQuotient 30 (etaExponent i) τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hA
    have hgχ := MonoidHom.mem_ker.mp (eta_character_one_on_delta i hg)
    have h := TauCeti.slash_mapGL_eq_smul_of_mem_functionCharSpace
      (etaQuotient_mem_functionCharSpace (eta_weight i) (eta_first_congruence i)
        (eta_second_congruence i)) g
    change etaQuotientChar 30 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i) ((Gamma0Map 30).toHomUnits g) = 1 at hgχ
    simpa [hgχ] using h
  holo' := mdifferentiable_etaQuotient 30 _
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isBoundedAtImInfty_etaQuotient_slash_iff 30 _ (eta_weight i) γ).mpr
      ((forall_etaQuotientOrder_iff 30 _).mpr (eta_nonneg_orders i) _)

theorem qExpansion_etaPiece (i : Fin 7) :
    UpperHalfPlane.qExpansion 1 (etaPiece i) = (etaSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 30 (etaExponent i) _ (eta_order_infinity i)

/-- The five weight-two modular forms used to compute the quadrics. -/
noncomputable def etaForm (i : Fin 5) : ModularForm ((gammaDelta 30 D).map (mapGL ℝ)) 2 :=
  ![etaPiece 0, etaPiece 1, etaPiece 2, etaPiece 3 - etaPiece 4, etaPiece 5 - etaPiece 6] i

theorem one_mem_eta_periods : (1 : ℝ) ∈ ((gammaDelta 30 D).map (mapGL ℝ)).strictPeriods := by
  apply Subgroup.mem_strictPeriods_iff.mpr
  apply Subgroup.map_mono (gamma1_le_gammaDelta 30 D)
  exact Subgroup.mem_strictPeriods_iff.mp (one_mem_strictPeriods_Gamma1_map 30)

theorem qExpansion_etaForm (i : Fin 5) :
    UpperHalfPlane.qExpansion 1 (etaForm i) = (formSeries i).map (Int.castRingHom ℂ) := by
  fin_cases i <;>
    simp only [etaForm, formSeries, Fin.reduceFinMk, Matrix.cons_val, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_eta_periods, qExpansion_etaPiece, map_sub]

end Paper60.Row30
