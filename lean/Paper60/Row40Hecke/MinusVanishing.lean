import Paper60.Row40Hecke.MinusHecke
import Paper60.Row40Hecke.DimensionX

/-! # T₇ vanishes on the −1 eigenspace of δ at level 40

* The four explicit forms `minusBasis` (products of weight-one Eisenstein series and their U₂
  images) are independent: their coefficients at 1, 2, 4, 5 form an invertible matrix.
* They lie in the −1 eigenspace of δ, whose complement, the +1 eigenspace, has dimension five
  (`finrank_eigenspace_delta_one`). Since dim S₂(Γ_Δ(40)) ≤ 9 (`DimX.finrank_SX_le`), the −1
  eigenspace is exactly their span.
* T₇ preserves the −1 eigenspace. The coefficients of T₇ b at the pivots are the coefficients of b
  at 7, 14, 28, 35, 56 and 70, which vanish because the forms have CM by ℚ(i) and 7 is inert.
  Hence T₇ b = 0 for each basis form, and T₇ vanishes on the −1 eigenspace.

`T7X_minus` is the input `hminus` of `identity_of_minus` and of the companion's
`Realization.row16_of_vanishing`. -/

namespace Paper60.Row40Hecke.Minus

open UpperHalfPlane Module

noncomputable section

attribute [local instance] DimX.finiteDimensional_SX

/-- The span of the four explicit −1 forms. -/
abbrev W : Submodule ℂ SX := Submodule.span ℂ (Set.range minusBasis)

theorem coeffX_sum (c : Fin 4 → ℂ) (m : Fin 4) :
    coeffX (pivotsM m) (∑ j, c j • minusBasis j) =
      ∑ j, c j * GaussianInt.toComplex (pivotMatrix j m) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, coeffX_minusBasis, smul_eq_mul]

/-- A combination of the four forms with vanishing pivot coefficients is trivial. -/
theorem coeffs_eq_zero (c : Fin 4 → ℂ)
    (h : ∀ m : Fin 4, coeffX (pivotsM m) (∑ j, c j • minusBasis j) = 0) : c = 0 :=
  eq_zero_of_pivots c fun m ↦ (coeffX_sum c m).symm.trans (h m)

theorem minusBasis_linearIndependent : LinearIndependent ℂ minusBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := coeffs_eq_zero c fun m ↦ by rw [hc, map_zero]
  exact fun j ↦ congrFun h0 j

theorem finrank_W : finrank ℂ W = 4 := by
  rw [finrank_span_eq_card minusBasis_linearIndependent, Fintype.card_fin]

theorem W_le_minus : W ≤ Module.End.eigenspace delta (-1) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, delta_minusBasis, neg_one_smul]

private theorem disjoint_plus_W : Disjoint (Module.End.eigenspace delta 1) W := by
  rw [Submodule.disjoint_def]
  intro f hp hw
  have hm := Module.End.mem_eigenspace_iff.mp (W_le_minus hw)
  rw [Module.End.mem_eigenspace_iff, one_smul] at hp
  have h2 : (2 : ℂ) • f = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hp]
    rw [hm, neg_one_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The −1 eigenspace of δ is spanned by the four explicit forms.** -/
theorem mem_W_of_minus {f : SX} (hf : delta f = -f) : f ∈ W := by
  have htop : Module.End.eigenspace delta 1 ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Module.End.eigenspace delta 1) W
    rw [disjoint_iff.mp disjoint_plus_W, finrank_bot, add_zero, finrank_eigenspace_delta_one,
      finrank_W] at h
    have hle := Submodule.finrank_le (Module.End.eigenspace delta 1 ⊔ W)
    have h9 := DimX.finrank_SX_le
    omega
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := f))
  have hv' : delta v = v := by
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv
    exact hv
  have hw' : delta w = -w := by
    have := Module.End.mem_eigenspace_iff.mp (W_le_minus hw)
    rwa [neg_one_smul] at this
  rw [map_add, hv', hw', neg_add] at hf
  have hvv : v = -v := add_right_cancel hf
  have hv0 : v = 0 := by
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hvv]
      exact add_neg_cancel v
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hv0, zero_add]
  exact hw

/-- The coefficients of the four forms at 7m and 14m vanish for the pivots m. -/
theorem coeffPZ_seven : ∀ m : Fin 4,
    coeffPZ psi5Z (7 * pivotsM m) = 0 ∧ coeffPZ psi5Z (2 * (7 * pivotsM m)) = 0 ∧
      coeffPZ psi5barZ (7 * pivotsM m) = 0 ∧ coeffPZ psi5barZ (2 * (7 * pivotsM m)) = 0 := by
  decide +kernel

private theorem not_seven_dvd : ∀ m : Fin 4, ¬ 7 ∣ pivotsM m := by decide

theorem coeffX_T7X_minusBasis (j m : Fin 4) : coeffX (pivotsM m) (T7X (minusBasis j)) = 0 := by
  rw [coeffX_T7X _ (not_seven_dvd m)]
  obtain ⟨h1, h2, h3, h4⟩ := coeffPZ_seven m
  fin_cases j
  · change coeffX _ P1 = 0
    rw [coeffX_P1, h1, map_zero]
  · change coeffX _ (U2X P1) = 0
    rw [coeffX_U2X, coeffX_P1, h2, map_zero]
  · change coeffX _ P2 = 0
    rw [coeffX_P2, h3, map_zero]
  · change coeffX _ (U2X P2) = 0
    rw [coeffX_U2X, coeffX_P2, h4, map_zero]

theorem T7X_minusBasis (j : Fin 4) : T7X (minusBasis j) = 0 := by
  have hmem : T7X (minusBasis j) ∈ W :=
    mem_W_of_minus (delta_heckeH_of_minus 7 (delta_minusBasis j))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have h0 := coeffs_eq_zero c fun m ↦ by rw [hc, coeffX_T7X_minusBasis]
  rw [← hc, h0]
  simp

/-- **T₇ vanishes on the −1 eigenspace of δ on S₂(Γ_Δ(40)).** -/
theorem T7X_minus : ∀ f : SX, delta f = -f → T7X f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_W_of_minus hf)
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, T7X_minusBasis, smul_zero]

/-- **The identity on the whole cusp space of X.** -/
theorem identity : (32 : ℂ) • (1 - delta) = (BX - 4) * (BX - 16) :=
  identity_of_minus T7X_minus

end
end Paper60.Row40Hecke.Minus
