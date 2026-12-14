import Paper60.SectionEight.DiamondMatrix

/-! # A fixed-point involution centralizing a nontrivial diamond on X₁(22)

The trace-zero representative W of the Atkin–Lehner class at 2 has square
−I. For the representative D of the diamond 3, the matrix (DW)⁻¹WD has
lower row (176, −21), congruent to (0, 1) modulo 22.
-/

namespace Paper60.SectionEight.DiamondInvolution

open Matrix Matrix.SpecialLinearGroup TauCeti
open Paper60.Analytic Paper60.ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

open DiamondMatrix

theorem modular_group : ∃ M : Subgroup (Aut (gammaDelta 22 (pmOne 22))),
    ∀ u, u ∈ M ↔ IsModular u := DiamondMatrix.modular_group 22

private def W : SL(2, ℝ) :=
  ⟨(Real.sqrt 2)⁻¹ • !![8, -3; 22, -8], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def D : SL(2, ℝ) := ⟨!![-7, 1; -22, 3], by norm_num [det_fin_two_of]⟩

private theorem hW : NormalizerLean.IsAtkinLehner 22 2 W :=
  ⟨4, -3, 1, -4, by decide, by norm_num [W]⟩

private theorem hD : NormalizerLean.IsAtkinLehner 22 1 D :=
  ⟨-7, 1, -1, 3, by decide, by norm_num [D]⟩

private theorem W_not_mem : W ∉ R 22 := by
  intro hm
  have h := (NormalizerLean.isAtkinLehner_one_iff' 22 W).mpr
    (NormalizerLean.GammaDeltaR_le_Gamma0R hm)
  exact absurd (NormalizerLean.isAtkinLehner_unique (by decide : 2 ∣ 22) (one_dvd _) hW h)
    (by decide)

private theorem D_not_mem : D ∉ R 22 := by
  intro hm
  obtain ⟨u, hu, he⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR
    (a := -7) (b := 1) (c := -22) (d := 3) (by norm_num [D]) hm
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl <;> exact absurd he (by decide)

private theorem W_sq : W ^ 2 = -1 := by
  apply Subtype.ext
  rw [sq, coe_mul, coe_neg, coe_one]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num) (W := !![8, -3; 22, -8]) (A := !![8, -3; 22, -8]) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem commutator_mem : (D * W)⁻¹ * (W * D) ∈ R 22 := by
  let C : SL(2, ℝ) := ⟨!![67, -8; 176, -21], by norm_num [det_fin_two_of]⟩
  have he : (D * W)⁻¹ * (W * D) = C := by
    rw [inv_mul_eq_iff_eq_mul]
    apply Subtype.ext
    rw [coe_mul, coe_mul, coe_mul]
    change ((Real.sqrt 2)⁻¹ • !![8, -3; 22, -8]) * !![-7, 1; -22, 3] =
      !![-7, 1; -22, 3] * ((Real.sqrt 2)⁻¹ • !![8, -3; 22, -8]) * !![67, -8; 176, -21]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_fin_two, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [he]
  exact NormalizerLean.mem_GammaDeltaR_of_entries
    (a := 67) (b := -8) (c := 8) (d := -21) (u := 1)
    (by decide) (by norm_num [C]) (Subgroup.one_mem _) (by decide)

set_option maxHeartbeats 1500000 in
/-- A modular involution with a fixed point commutes with a nonidentity
deck transformation of X₁(22) → X₀(22). -/
theorem witnesses : ∃ w d : Aut (gammaDelta 22 (pmOne 22)),
    IsModular w ∧ orderOf w = 2 ∧ (∃ x, w x = x) ∧ d ≠ 1 ∧
    (∀ x, forget (le_top : pmOne 22 ≤ ⊤) (d x) = forget (le_top : pmOne 22 ≤ ⊤) x) ∧
    Commute w d := by
  let w := atkin (by decide : 2 ∣ 22) hW
  let d := atkin (one_dvd _) hD
  refine ⟨act w, act d, normalizerAut_isModular w, ?_, fixed_of_trace_zero w W rfl (by simp [W]),
    mt (act_eq_one_iff d D rfl).mp D_not_mem, ?_, ?_⟩
  · have hs : act w ^ 2 = 1 := by
      rw [← map_pow]
      apply (act_eq_one_iff _ (W ^ 2) (map_pow projSL W 2).symm).mpr
      rw [W_sq, R, ← gammaDeltaReal_eq_normalizerLean]
      exact neg_one_mem_gammaDeltaReal 22 (pmOne 22) (Subgroup.mem_zpowers _)
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hs) with h | h
    · exact (W_not_mem ((act_eq_one_iff w W rfl).mp (orderOf_eq_one_iff.mp h))).elim
    · exact h
  · exact diamond_over hD
  · change act w * act d = act d * act w
    symm
    rw [← map_mul, ← map_mul, ← inv_mul_eq_one]
    rw [← map_inv, ← map_mul]
    apply (act_eq_one_iff _ ((D * W)⁻¹ * (W * D)) ?_).mpr commutator_mem
    simp only [map_mul, map_inv]
    rfl

end

end Paper60.SectionEight.DiamondInvolution
