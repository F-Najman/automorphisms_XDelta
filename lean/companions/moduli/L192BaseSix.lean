import Paper60.NearHurwitzWork.L192Six
import Paper60.X0Aut.ModularCount

/-! The elliptic element used upstairs at level 192 also normalizes Γ₀(192).
We adapt the argument of X0Aut.L48Six0. Here every unit modulo eight
is self-inverse, so a − d is divisible by eight for every Γ₀(192) matrix.
The same nonintegral entries prove that the order stays six downstairs. -/

namespace Paper60.X0Aut.L192

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open Paper60.NearHurwitzWork.L192 (sN sN_mul_self sN_ne_zero Mr coe_Mr coe_Mr_inv coe_map conj_key conj_key'
  τ0 coe_τ0 τ0_quadratic Mr_smul_τ0 coe_Mr_sq coe_Mr_cube Mr_pow_six)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 192 ⊤

theorem mem_H_iff (g : SL(2, ℤ)) : g ∈ H ↔ ((g 1 0 : ℤ) : ZMod 192) = 0 := by
  rw [H, gammaDelta_top, Gamma0_mem]

/-! ### `Γ₀(192)` inside `SL₂(ℝ)` -/

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal 192 ⊤

/-- An integral matrix of determinant one with lower-left entry divisible by 192 lies in `K0`. -/
theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod 192) = 0) : g ∈ K0 := by
  let h' : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact hdet⟩
  have h'10 : h' 1 0 = c := rfl
  refine Subgroup.mem_map.mpr ⟨h', (mem_H_iff h').mpr (by rw [h'10]; exact hc), ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Conjugation by `M^{±1}` preserves `Γ₀(192)`. -/
theorem conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    Mr * γ * Mr⁻¹ ∈ K0 ∧ Mr⁻¹ * γ * Mr ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  have h0 := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 192).mp h0
  have hc : ((h 1 0 : ℤ) : ZMod 8) = 0 := by
    rw [hc₀]
    push_cast
    rw [show (192 : ZMod 8) = 0 by decide, zero_mul]
  have hdet := congrArg (Int.cast : ℤ → ZMod 8) hdetZ
  push_cast at hdet
  rw [hc, mul_zero, sub_zero] at hdet
  have check : ∀ a d : ZMod 8, a * d = 1 → a - d = 0 := by decide
  have hd : ((h 0 0 - h 1 1 : ℤ) : ZMod 8) = 0 := by push_cast; exact check _ _ hdet
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hd
  have ha : h 0 0 = h 1 1 + 8 * k := by push_cast at hk; omega
  have hs := sN_mul_self
  have h192 : (192 : ℝ) ≠ 0 := by norm_num
  constructor
  · refine mem_K0_of _ (h 1 1 - 24 * h 0 1) (k + 3 * h 0 1 - c₀) (-192 * h 0 1)
      (h 0 0 + 24 * h 0 1) ?_ ?_ ?_
    · push_cast at hc₀
      linear_combination hdetZ + h 0 1 * hc₀ - 24 * h 0 1 * ha
    · rw [coe_mul, coe_mul, coe_Mr, coe_Mr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs h192 (conj_key _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show (192 : ZMod 192) = 0 by decide]
      ring
  · refine mem_K0_of _ (24 * c₀ + h 1 1) (-c₀) (192 * (3 * c₀ - h 0 1 - k))
      (h 0 0 - 24 * c₀) ?_ ?_ ?_
    · push_cast at hc₀
      linear_combination hdetZ + h 0 1 * hc₀ + 24 * c₀ * ha
    · rw [coe_mul, coe_mul, coe_Mr, coe_Mr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs h192 (conj_key' _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show (192 : ZMod 192) = 0 by decide]
      ring

theorem Mr_mem_normalizer : Mr ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

/-! ### Passing to `PSL₂(ℝ)` -/

abbrev piZ : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem ker_piZ_le : piZ.ker ≤ K0 := by
  rw [QuotientGroup.ker_mk']
  intro g hg
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact K0.one_mem
  · exact neg_one_mem_gammaDeltaReal 192 ⊤ (Subgroup.mem_top _)

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal 192 ⊤).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

theorem piMr_mem : piZ Mr ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change Mr ∈ (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact Mr_mem_normalizer

abbrev gE : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨piZ Mr, piMr_mem⟩

/-- The modular automorphism induced by `M`. -/
def eAut : Analytic.Aut H := Analytic.normalizerAut gE

theorem eAut_isModular : Analytic.IsModular eAut := Analytic.normalizerAut_isModular gE

theorem eAut_pow_eq_one_iff (k : ℕ) : eAut ^ k = 1 ↔ Mr ^ k ∈ K0 := by
  rw [eAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow]

/-! ### The order of `M` modulo `Γ₀(192)` -/

theorem int_entry {g : SL(2, ℝ)} (hg : g ∈ K0) (i j : Fin 2) :
    ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = n := by
  obtain ⟨h, -, rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨h i j, by simp⟩

theorem Mr_sq_not_mem : Mr ^ 2 ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 1
  rw [coe_Mr_sq] at hn
  simp at hn
  have : ((8 * n : ℤ) : ℝ) = -1 := by
    push_cast
    rw [← hn]
    field_simp
  have h' : 8 * n = -1 := by exact_mod_cast this
  omega

theorem Mr_cube_not_mem : Mr ^ 3 ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 0
  rw [coe_Mr_cube] at hn
  simp at hn
  have hsq : ((n ^ 2 : ℤ) : ℝ) = 3 := by
    push_cast
    rw [← hn]
    field_simp
    rw [show sN ^ 2 = 192 by nlinarith [sN_mul_self]]
    norm_num
  have h3 : n ^ 2 = 3 := by exact_mod_cast hsq
  have h1 : -2 < n := by nlinarith
  have h2 : n < 2 := by nlinarith
  interval_cases n <;> norm_num at h3

/-- **`M` has order six modulo `Γ₀(192)`.** -/
theorem orderOf_eAut : orderOf eAut = 6 := by
  have h6 : eAut ^ 6 = 1 := by
    rw [eAut_pow_eq_one_iff, Mr_pow_six]
    exact neg_one_mem_gammaDeltaReal 192 ⊤ (Subgroup.mem_top _)
  have hd : orderOf eAut ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have h2 : ¬ orderOf eAut ∣ 2 := fun h ↦
    Mr_sq_not_mem ((eAut_pow_eq_one_iff 2).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  have h3 : ¬ orderOf eAut ∣ 3 := fun h ↦
    Mr_cube_not_mem ((eAut_pow_eq_one_iff 3).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  generalize orderOf eAut = n at hd h2 h3
  have hn : n ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> revert h2 h3 hd <;> decide

/-! ### The fixed point -/

/-- `τ₀ = 1/8 + i √3/24`, the fixed point of `M` in `ℍ`. -/
abbrev x1 : Analytic.Curve H := .ofQuotient (Quotient.mk'' τ0)

/-- **`M` fixes the image of `τ₀`.** -/
theorem eAut_x1 : eAut x1 = x1 := by
  change Subgroup.compactifiedQuotientConj _ (.ofQuotient (Quotient.mk'' τ0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofQuotient]
  congr 1
  change Quotient.mk _ ((piZ Mr : PSL(2, ℝ)) • τ0) = Quotient.mk _ τ0
  congr 1
  exact Mr_smul_τ0

end

end Paper60.X0Aut.L192

#print axioms Paper60.X0Aut.L192.orderOf_eAut
#print axioms Paper60.X0Aut.L192.eAut_x1
