import Paper60.SectionEight.DiamondMatrix
import Paper60.SectionEight.DiamondDeck
import Paper60.SectionEight.DiamondCovers

/-! # A free order-eight automorphism on X₁(30)

The Atkin–Lehner matrix at 2 squares to a generator of the four diamonds.
The Fricke involution inverts the matrix itself, giving a dihedral subgroup
of the modular group.
-/

namespace Paper60.SectionEight.ThirtyMatrices

open Matrix Matrix.SpecialLinearGroup TauCeti
open Paper60.Analytic Paper60.ClaudeWork.DescentModular DiamondMatrix
open NormalizerLean (pmOne)
open scoped MatrixGroups

noncomputable section

private def T : SL(2, ℝ) :=
  ⟨(Real.sqrt 2)⁻¹ • !![2, 1; 30, 16], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def W : SL(2, ℝ) :=
  ⟨(Real.sqrt 30)⁻¹ • !![0, -1; 30, 0], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private def D : SL(2, ℝ) := ⟨!![17, 9; 270, 143], by norm_num [det_fin_two_of]⟩

private theorem hT : NormalizerLean.IsAtkinLehner 30 2 T :=
  ⟨1, 1, 1, 8, by decide, by norm_num [T]⟩

private theorem hW : NormalizerLean.IsAtkinLehner 30 30 W :=
  ⟨0, -1, 1, 0, by decide, by norm_num [W]⟩

private theorem hD : NormalizerLean.IsAtkinLehner 30 1 D :=
  ⟨17, 9, 9, 143, by decide, by norm_num [D]⟩

private theorem T_sq : T ^ 2 = D := by
  apply Subtype.ext
  rw [sq, coe_mul]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num) (W := !![2, 1; 30, 16]) (A := !![2, 1; 30, 16]) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D]

private theorem W_sq : W ^ 2 = -1 := by
  apply Subtype.ext
  rw [sq, coe_mul, coe_neg, coe_one]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 30))
    (by norm_num) (W := !![0, -1; 30, 0]) (A := !![0, -1; 30, 0]) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem TWT : T * W * T = W := by
  apply Subtype.ext
  rw [coe_mul, coe_mul]
  change ((Real.sqrt 2)⁻¹ • !![2, 1; 30, 16] : Matrix (Fin 2) (Fin 2) ℝ) *
    ((Real.sqrt 30)⁻¹ • !![0, -1; 30, 0]) * ((Real.sqrt 2)⁻¹ • !![2, 1; 30, 16]) =
    (Real.sqrt 30)⁻¹ • !![0, -1; 30, 0]
  conv_lhs =>
    lhs
    rw [Matrix.mul_smul]
  rw [Matrix.smul_mul]
  congr 1
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow,
    Real.sq_sqrt (by norm_num), mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem D_sq_not_mem : D ^ 2 ∉ R 30 := by
  intro hm
  obtain ⟨u, hu, he⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR
    (a := 2719) (b := 1440) (c := 43200) (d := 22879)
    (by rw [sq, coe_mul]; norm_num [D, mul_fin_two]) hm
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl <;> exact absurd he (by decide)

abbrev K := DiamondDeck.group (le_top : pmOne 30 ≤ ⊤)

theorem card_deck : Nat.card K = 4 :=
  (DiamondDeck.card_group _ DiamondCovers.cover_30.2).trans DiamondCovers.cover_30.1

set_option maxHeartbeats 1800000 in
theorem witnesses : ∃ t w : Aut (gammaDelta 30 (pmOne 30)),
    IsModular t ∧ orderOf t = 8 ∧ t ^ 2 ∈ K ∧ IsModular w ∧ orderOf w = 2 ∧
    (∃ x, w x = x) ∧ w * t * w⁻¹ = t⁻¹ := by
  let t := atkin (by decide : 2 ∣ 30) hT
  let w := atkin (dvd_refl _) hW
  let d := atkin (one_dvd _) hD
  have he : t ^ 2 = d := by
    apply Subtype.ext
    exact (map_pow projSL T 2).symm.trans (congrArg projSL T_sq)
  have hk : act t ^ 2 ∈ K := by
    rw [← map_pow, he]
    exact diamond_over hD
  have h8 : act t ^ 8 = 1 := by
    have h := K.orderOf_dvd_natCard hk
    rw [card_deck, orderOf_dvd_iff_pow_eq_one, ← pow_mul] at h
    exact h
  have h4 : act t ^ 4 ≠ 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, ← map_pow, he, ← map_pow]
    exact mt (act_eq_one_iff _ (D ^ 2) (map_pow projSL D 2).symm).mp D_sq_not_mem
  have ht : orderOf (act t) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) h4 h8
  have hw : act w ^ 2 = 1 := by
    rw [← map_pow]
    apply (act_eq_one_iff _ (W ^ 2) (map_pow projSL W 2).symm).mpr
    rw [W_sq, R, ← gammaDeltaReal_eq_normalizerLean]
    exact neg_one_mem_gammaDeltaReal 30 (pmOne 30) (Subgroup.mem_zpowers _)
  have hc : act w * act t * (act w)⁻¹ = (act t)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    rw [← mul_assoc, ← map_mul, ← map_mul]
    exact congrArg act (Subtype.ext (show projSL T * projSL W * projSL T = projSL W by
      rw [← map_mul, ← map_mul, TWT]))
  refine ⟨act t, act w, normalizerAut_isModular t, ht, hk, normalizerAut_isModular w, ?_,
    fixed_of_trace_zero w W rfl (by simp [W]), hc⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hw) with h | h
  · rw [orderOf_eq_one_iff.mp h, one_mul, inv_one, mul_one] at hc
    exact (h4 (by rw [show 4 = 2 * 2 by decide, pow_mul, sq (act t),
      show act t * act t = 1 from eq_inv_iff_mul_eq_one.mp hc, one_pow])).elim
  · exact h

end
end Paper60.SectionEight.ThirtyMatrices
