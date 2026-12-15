import Paper60.AutomorphismLiftingWork.L48Six
import Paper60.Gamma0SixtyThree

/-! # An order-six modular automorphism of `X₀(48)` with a fixed point in `ℍ`

Port of `L48Six` from `Γ_Δ(48)` to `Γ₀(48)`. The elliptic element `M = (1/√48)(12 -1; 48 0)` of
the normalizer conjugates `γ = (a b; 48c₀ d) ∈ Γ₀(48)` to an integral matrix with lower-left entry
`-48b`, using only `a ≡ d mod 4`. As in `L48Six`, `M²` and `M³` are not integral and `M⁶ = -1`, so the
induced automorphism of `X₀(48)` has order six, and it fixes the image of `τ₀ = 1/8 + i√3/24`. -/

namespace Paper60.X0Aut.L48

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open Paper60.L48 (s48 s48_mul_self s48_ne_zero Mr coe_Mr coe_Mr_inv coe_map conj_key conj_key'
  τ0 coe_τ0 τ0_quadratic Mr_smul_τ0 coe_Mr_sq coe_Mr_cube Mr_pow_six)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 48 ⊤

theorem mem_H_iff (g : SL(2, ℤ)) : g ∈ H ↔ ((g 1 0 : ℤ) : ZMod 48) = 0 := by
  rw [H, gammaDelta_top, Gamma0_mem]

/-! ### `Γ_Δ(48)` inside `SL₂(ℝ)` -/

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal 48 ⊤

/-- An integral matrix of determinant one with lower-left entry divisible by 48 lies in `K0`. -/
theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod 48) = 0) : g ∈ K0 := by
  let h' : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact hdet⟩
  have h'10 : h' 1 0 = c := rfl
  refine Subgroup.mem_map.mpr ⟨h', (mem_H_iff h').mpr (by rw [h'10]; exact hc), ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Conjugation by `M^{±1}` preserves `Γ₀(48)`. -/
theorem conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    Mr * γ * Mr⁻¹ ∈ K0 ∧ Mr⁻¹ * γ * Mr ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  have h0 := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 48) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 48) * ((h 1 1 : ℤ) : ZMod 48) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 48) * h0
  have check : ∀ d a : ZMod 48, a * d = 1 → 12 * (a - d) = 0 := by
    decide +kernel
  have hae := check _ _ had
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp h0
  have hae' : ((12 * (h 0 0 - h 1 1) : ℤ) : ZMod 48) = 0 := by push_cast; exact hae
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp hae'
  have ha : h 0 0 = h 1 1 + 4 * k := by push_cast at hk; omega
  have hs := s48_mul_self
  have h48 : (48 : ℝ) ≠ 0 := by norm_num
  constructor
  · refine mem_K0_of _ (h 1 1 - 12 * h 0 1) (k + 3 * h 0 1 - c₀) (-48 * h 0 1)
      (h 0 0 + 12 * h 0 1) ?_ ?_ ?_
    · push_cast at hc₀
      linear_combination hdetZ + h 0 1 * hc₀ - 12 * h 0 1 * ha
    · rw [coe_mul, coe_mul, coe_Mr, coe_Mr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs h48 (conj_key _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show (48 : ZMod 48) = 0 by decide]
      ring
  · refine mem_K0_of _ (12 * c₀ + h 1 1) (-c₀) (48 * (3 * c₀ - h 0 1 - k))
      (h 0 0 - 12 * c₀) ?_ ?_ ?_
    · push_cast at hc₀
      linear_combination hdetZ + h 0 1 * hc₀ + 12 * c₀ * ha
    · rw [coe_mul, coe_mul, coe_Mr, coe_Mr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs h48 (conj_key' _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show (48 : ZMod 48) = 0 by decide]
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
  · exact neg_one_mem_gammaDeltaReal 48 ⊤ (Subgroup.mem_top _)

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal 48 ⊤).map piZ = _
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

/-! ### The order of `M` modulo `Γ_Δ(48)` -/

theorem int_entry {g : SL(2, ℝ)} (hg : g ∈ K0) (i j : Fin 2) :
    ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = n := by
  obtain ⟨h, -, rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨h i j, by simp⟩

theorem Mr_sq_not_mem : Mr ^ 2 ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 1
  rw [coe_Mr_sq] at hn
  simp at hn
  have : ((4 * n : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h' : 4 * n = -1 := by exact_mod_cast this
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
    rw [show s48 ^ 2 = 48 by nlinarith [s48_mul_self]]
    norm_num
  have h3 : n ^ 2 = 3 := by exact_mod_cast hsq
  have h1 : -2 < n := by nlinarith
  have h2 : n < 2 := by nlinarith
  interval_cases n <;> norm_num at h3

/-- **`M` has order six modulo `Γ_Δ(48)`.** -/
theorem orderOf_eAut : orderOf eAut = 6 := by
  have h6 : eAut ^ 6 = 1 := by
    rw [eAut_pow_eq_one_iff, Mr_pow_six]
    exact neg_one_mem_gammaDeltaReal 48 ⊤ (Subgroup.mem_top _)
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

end Paper60.X0Aut.L48

#print axioms Paper60.X0Aut.L48.orderOf_eAut
#print axioms Paper60.X0Aut.L48.eAut_x1
