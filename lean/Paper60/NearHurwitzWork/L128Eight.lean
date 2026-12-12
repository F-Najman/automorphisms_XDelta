import Paper60.NearHurwitzWork.L128Genus
import Paper60.AutomorphismLiftingWork.L36Six
import Paper60.Congruence
import NormalizerLean.AtkinLehner

/-! # An order-eight modular automorphism of `X_Δ(128)` fixing the cusp `∞`

`t = (1 1/8; 0 1)`, i.e. `τ ↦ τ + 1/8` (`NormalizerLean.S 8`), normalizes `Γ_Δ(128)`,
`Δ = {d ≡ ±1, ±7 mod 16}`: for `γ = (a b; 128 c₀ d) ∈ Γ_Δ(128)` we have `a ≡ d mod 8`
(`ad ≡ 1` and `d² ≡ 1 mod 8`), say `d - a = 8 e`, and

* `t γ t⁻¹ = (a + 16 c₀, b + e - 2 c₀; 128 c₀, d - 16 c₀)`,
* `t⁻¹ γ t = (a - 16 c₀, b - e - 2 c₀; 128 c₀, d + 16 c₀)`,

whose lower-right entries are `≡ d mod 16`.  Since `t^k = (1 k/8; 0 1)`, the induced automorphism
has exact order `8`, and it fixes the cusp `∞`. -/

namespace Paper60.NearHurwitzWork.L128

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup NormalizerLean
open scoped MatrixGroups OnePoint

noncomputable section

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal 128 D128

/-- An integral matrix of determinant one with the congruences of `Γ_Δ(128)` lies in `K0`. -/
theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod 128) = 0) (hd : ((d : ℤ) : ZMod 128) ∈ S128) : g ∈ K0 := by
  let h' : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact hdet⟩
  have h'10 : h' 1 0 = c := rfl
  have h'11 : h' 1 1 = d := rfl
  refine Subgroup.mem_map.mpr ⟨h', (mem_H_iff h').mpr ⟨by rw [h'10]; exact hc,
    by rw [h'11]; exact hd⟩, ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem coe_map (h : SL(2, ℤ)) :
    ((map (Int.castRingHom ℝ) h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((h 0 0 : ℤ) : ℝ), (h 0 1 : ℝ); (h 1 0 : ℝ), (h 1 1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugation by `t^{±1}` preserves `Γ_Δ(128)`. -/
theorem conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    S 8 * γ * (S 8)⁻¹ ∈ K0 ∧ (S 8)⁻¹ * γ * S 8 ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 128) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 128) * ((h 1 1 : ℤ) : ZMod 128) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 128) * h0
  have check : ∀ d ∈ S128, ∀ a : ZMod 128, a * d = 1 →
      16 * (d - a) = 0 ∧ ∀ x : ZMod 128, d - 16 * x ∈ S128 ∧ d + 16 * x ∈ S128 := by
    decide +kernel
  obtain ⟨hae, hres⟩ := check _ h1 _ had
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0
  have hae' : ((16 * (h 1 1 - h 0 0) : ℤ) : ZMod 128) = 0 := by push_cast; exact hae
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp hae'
  have hd : h 1 1 = h 0 0 + 8 * k := by push_cast at hk; omega
  push_cast at hc₀
  obtain ⟨e2, e4⟩ := hres ((c₀ : ℤ) : ZMod 128)
  constructor
  · refine mem_K0_of _ (h 0 0 + 16 * c₀) (h 0 1 + k - 2 * c₀) (128 * c₀) (h 1 1 - 16 * c₀)
      ?_ ?_ ?_ ?_
    · linear_combination hdetZ + h 0 1 * hc₀ + 16 * c₀ * hd
    · rw [coe_mul, coe_mul, coe_map, coe_S, coe_S_inv, hc₀, hd, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide]
      ring
    · push_cast
      exact e2
  · refine mem_K0_of _ (h 0 0 - 16 * c₀) (h 0 1 - k - 2 * c₀) (128 * c₀) (h 1 1 + 16 * c₀)
      ?_ ?_ ?_ ?_
    · linear_combination hdetZ + h 0 1 * hc₀ - 16 * c₀ * hd
    · rw [coe_mul, coe_mul, coe_map, coe_S, coe_S_inv, hc₀, hd, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide]
      ring
    · push_cast
      exact e4

theorem S8_mem_normalizer : S 8 ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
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
  · exact neg_one_mem_gammaDeltaReal 128 D128 neg_one_mem_D128

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal 128 D128).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

theorem piS8_mem : piZ (S 8) ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change S 8 ∈
    (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact S8_mem_normalizer

abbrev gT : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨piZ (S 8), piS8_mem⟩

/-- The modular automorphism `τ ↦ τ + 1/8`. -/
def tAut : Analytic.Aut H := Analytic.normalizerAut gT

theorem tAut_isModular : Analytic.IsModular tAut := Analytic.normalizerAut_isModular gT

theorem tAut_pow_eq_one_iff (k : ℕ) : tAut ^ k = 1 ↔ S 8 ^ k ∈ K0 := by
  rw [tAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow]

theorem int_entry {g : SL(2, ℝ)} (hg : g ∈ K0) (i j : Fin 2) :
    ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = n := by
  obtain ⟨h, -, rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨h i j, by simp⟩

theorem S8_pow_not_mem {k : ℕ} (hk : ¬ (8 : ℤ) ∣ k) : S 8 ^ k ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 1
  rw [coe_S_pow] at hn
  simp at hn
  apply hk
  refine ⟨n, ?_⟩
  have : ((k : ℤ) : ℝ) = ((8 * n : ℤ) : ℝ) := by
    push_cast
    rw [← hn]
    field_simp
  exact_mod_cast this

theorem S8_pow_eight_mem : S 8 ^ 8 ∈ K0 := by
  refine mem_K0_of _ 1 1 0 1 (by norm_num) ?_ (by simp) (by decide +kernel)
  rw [coe_S_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- **`t` has order eight modulo `Γ_Δ(128)`.** -/
theorem orderOf_tAut : orderOf tAut = 8 := by
  have h8 : tAut ^ 8 = 1 := (tAut_pow_eq_one_iff 8).mpr S8_pow_eight_mem
  have hd : orderOf tAut ∣ 8 := orderOf_dvd_of_pow_eq_one h8
  have h4 : ¬ orderOf tAut ∣ 4 := fun h ↦
    S8_pow_not_mem (k := 4) (by decide)
      ((tAut_pow_eq_one_iff 4).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  generalize orderOf tAut = n at hd h4
  have hn : n ≤ 8 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> revert h4 hd <;> decide

/-! ### The fixed cusp -/

/-- The cusp `∞` of `X_Δ(128)`. -/
abbrev x0 : Analytic.Curve H := Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z 1)

/-- **`t` fixes the cusp `∞`.** -/
theorem tAut_x0 : tAut x0 = x0 := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z 1)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change (gT : PSL(2, ℝ)) • (sl2zToPSL2R 1 • (OnePoint.infty : OnePoint ℝ)) =
    sl2zToPSL2R 1 • OnePoint.infty
  simp only [map_one, one_smul]
  exact (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff (S 8)).mpr rfl

end

end Paper60.NearHurwitzWork.L128
