import Paper60.OpusBases.G42
import Paper60.AutomorphismLiftingWork.L36Six
import NormalizerLean.AtkinLehner

/-! # `X₀(42)`: an elliptic Atkin–Lehner involution with a fixed point

Queue item B4202. `gW = (1/√3)·[[−9, −2], [42, 9]]` (a `w₃`-type matrix) normalizes `Γ₀(42)`: for
`γ = [[a, b], [42c, d]]` both `gW γ gW⁻¹` and `gW⁻¹ γ gW` equal
`[[−27a + 126b − 252c + 28d, −6a + 27b − 56c + 6d], [42(3a − 14b + 27c − 3d), 28a − 126b + 252c − 27d]]`
(`conj_mem`). The induced modular automorphism `uW` has order 2 (`orderOf_uW`: `gW² = −1`, and
`gW ∉ Γ₀(42)` because `−3√3` is not an integer) and fixes the image of `τ₀ = (−9 + i√3)/42`
(`uW_fixed`). Order 2 filters no Riemann–Hurwitz candidate at 42 (item B4203 is blocked). -/

namespace Paper60.OpusBases.X42W

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup NormalizerLean
open Paper60.OpusBases.G42 (H Da mem_H_iff neg_one_mem_Da)
open scoped MatrixGroups UpperHalfPlane

noncomputable section

abbrev X := Analytic.Curve H

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal 42 Da

theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod 42) = 0) (hd : ((d : ℤ) : ZMod 42) ∈ G42.S) : g ∈ K0 := by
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
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) h : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      !![((h 0 0 : ℤ) : ℝ), (h 0 1 : ℝ); (h 1 0 : ℝ), (h 1 1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem s3ne : Real.sqrt 3 ≠ 0 := by positivity
theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

def gW : SL(2, ℝ) := ⟨(Real.sqrt 3)⁻¹ • !![-9, -2; 42, 9], by
  rw [Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin, inv_pow, sq3]; norm_num⟩

theorem coe_gW : (gW : Matrix (Fin 2) (Fin 2) ℝ) = (Real.sqrt 3)⁻¹ • !![-9, -2; 42, 9] := rfl

theorem coe_gW_inv : ((gW⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt 3)⁻¹ • !![9, 2; -42, -9] := by
  rw [coe_inv, coe_gW, adjugate_smul, adjugate_fin_two_of, Fintype.card_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem S_of_mul : ∀ x y : ZMod 42, x * y = 1 → y ∈ G42.S := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **`gW^{±1}` normalizes `Γ₀(42)`.** -/
theorem conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) : gW * γ * gW⁻¹ ∈ K0 ∧ gW⁻¹ * γ * gW ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, -⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 42).mp h0
  push_cast at hc
  have h3 := s3
  have h0' := s3ne
  have key : ∀ (A11 A12 A21 A22 : ℝ) (g' : SL(2, ℝ)),
      (g' : Matrix (Fin 2) (Fin 2) ℝ) = !![A11, A12; A21, A22] → True := fun _ _ _ _ _ _ ↦ trivial
  clear key
  let a' : ℤ := -27 * h 0 0 + 126 * h 0 1 - 252 * c + 28 * h 1 1
  let b' : ℤ := -6 * h 0 0 + 27 * h 0 1 - 56 * c + 6 * h 1 1
  let c' : ℤ := 42 * (3 * h 0 0 - 14 * h 0 1 + 27 * c - 3 * h 1 1)
  let d' : ℤ := 28 * h 0 0 - 126 * h 0 1 + 252 * c - 27 * h 1 1
  have hdet' : a' * d' - b' * c' = 1 := by
    simp only [a', b', c', d']
    rw [hc] at hdetZ
    linear_combination hdetZ
  have hc' : ((c' : ℤ) : ZMod 42) = 0 := by
    simp only [c']; push_cast; rw [show (42 : ZMod 42) = 0 by decide]; ring
  have hd' : ((d' : ℤ) : ZMod 42) ∈ G42.S := by
    apply S_of_mul ((a' : ℤ) : ZMod 42)
    have := congrArg (Int.cast : ℤ → ZMod 42) hdet'
    push_cast at this
    rw [hc'] at this
    simpa using this
  have hcR : ((h 1 0 : ℤ) : ℝ) = 42 * c := by exact_mod_cast hc
  constructor
  · refine mem_K0_of _ a' b' c' d' hdet' ?_ hc' hd'
    rw [coe_mul, coe_mul, coe_map, coe_gW, coe_gW_inv, hcR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a', b', c', d', Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      field_simp <;> (try rw [sq3]) <;> ring
  · refine mem_K0_of _ a' b' c' d' hdet' ?_ hc' hd'
    rw [coe_mul, coe_mul, coe_map, coe_gW, coe_gW_inv, hcR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a', b', c', d', Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      field_simp <;> (try rw [sq3]) <;> ring

theorem gW_mem_normalizer : gW ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

abbrev piZ : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem ker_piZ_le : piZ.ker ≤ K0 := by
  rw [QuotientGroup.ker_mk']
  intro g hg
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact K0.one_mem
  · exact neg_one_mem_gammaDeltaReal 42 Da neg_one_mem_Da

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal 42 Da).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

theorem pigW_mem : piZ gW ∈ Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change gW ∈ (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact gW_mem_normalizer

abbrev gN : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := ⟨piZ gW, pigW_mem⟩

/-- **The elliptic Atkin–Lehner involution of `X₀(42)`.** -/
def uW : Analytic.Aut H := Analytic.normalizerAut gN

theorem uW_pow_eq_one_iff (n : ℕ) : uW ^ n = 1 ↔ gW ^ n ∈ K0 := by
  rw [uW, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow]

theorem gW_sq : gW ^ 2 = -1 := by
  have h3 := s3
  have h0 := s3ne
  apply Subtype.ext
  rw [pow_two, coe_mul, coe_gW, coe_neg, coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    field_simp <;> (try rw [sq3]) <;> norm_num

theorem gW_not_mem : gW ∉ K0 := by
  intro h
  obtain ⟨γ, -, he⟩ := Subgroup.mem_map.mp h
  have h00 := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) he
  simp only [coe_map, coe_gW] at h00
  simp at h00
  have hk : ((γ 0 0 : ℤ) : ℝ) ^ 2 = 27 := by
    rw [h00]; field_simp; rw [sq3]; norm_num
  have hk' : (γ 0 0) ^ 2 = 27 := by exact_mod_cast hk
  have h1 : γ 0 0 ≤ 6 := by nlinarith
  have h2 : -6 ≤ γ 0 0 := by nlinarith
  interval_cases (γ 0 0) <;> omega

/-- **`uW` has order 2.** -/
theorem orderOf_uW : orderOf uW = 2 := by
  apply orderOf_eq_prime
  · rw [uW_pow_eq_one_iff, gW_sq]
    exact neg_one_mem_gammaDeltaReal 42 Da neg_one_mem_Da
  · intro h
    apply gW_not_mem
    have := (uW_pow_eq_one_iff 1).mp (by rw [pow_one]; exact h)
    rwa [pow_one] at this

def τ₀ : ℍ := ⟨(-9 + Real.sqrt 3 * Complex.I) / 42, by simp⟩

theorem gW_smul_τ₀ : gW • τ₀ = τ₀ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, sq3]; norm_num
  have hs0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s3ne
  have hτ : (τ₀ : ℂ) = (-9 + (Real.sqrt 3 : ℂ) * Complex.I) / 42 := rfl
  have key : 21 * (τ₀ : ℂ) ^ 2 + 9 * τ₀ + 1 = 0 := by
    rw [hτ]
    linear_combination (Complex.I ^ 2 / 84) * hs + (3 / 84 : ℂ) * Complex.I_sq
  have hden : (42 : ℂ) * τ₀ + 9 ≠ 0 := by
    rw [hτ]
    intro h0
    have : (Real.sqrt 3 : ℂ) * Complex.I = 0 := by linear_combination h0
    simp [hs0, Complex.I_ne_zero] at this
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change ((((Real.sqrt 3)⁻¹ • !![(-9 : ℝ), -2; 42, 9]) 0 0 : ℝ) * (τ₀ : ℂ) +
      (((Real.sqrt 3)⁻¹ • !![(-9 : ℝ), -2; 42, 9]) 0 1 : ℝ)) /
    ((((Real.sqrt 3)⁻¹ • !![(-9 : ℝ), -2; 42, 9]) 1 0 : ℝ) * (τ₀ : ℂ) +
      (((Real.sqrt 3)⁻¹ • !![(-9 : ℝ), -2; 42, 9]) 1 1 : ℝ)) = (τ₀ : ℂ)
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_neg]
  have e1 : ((Real.sqrt 3 : ℂ)⁻¹ * -9) * (τ₀ : ℂ) + (Real.sqrt 3 : ℂ)⁻¹ * -2 =
      (Real.sqrt 3 : ℂ)⁻¹ * (-9 * τ₀ - 2) := by ring
  have e2 : ((Real.sqrt 3 : ℂ)⁻¹ * 42) * (τ₀ : ℂ) + (Real.sqrt 3 : ℂ)⁻¹ * 9 =
      (Real.sqrt 3 : ℂ)⁻¹ * (42 * τ₀ + 9) := by ring
  rw [e1, e2, mul_div_mul_left _ _ (inv_ne_zero hs0), div_eq_iff hden]
  linear_combination (-2 : ℂ) * key

def x₀ : X := Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' τ₀)

/-- **`uW` fixes the image of `τ₀`.** -/
theorem uW_fixed : uW x₀ = x₀ := by
  change Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' ((piZ gW : PSL(2, ℝ)) • τ₀)) = x₀
  have : (piZ gW : PSL(2, ℝ)) • τ₀ = gW • τ₀ := rfl
  rw [this, gW_smul_τ₀]
  rfl

end

end Paper60.OpusBases.X42W

#print axioms Paper60.OpusBases.X42W.conj_mem
#print axioms Paper60.OpusBases.X42W.orderOf_uW
#print axioms Paper60.OpusBases.X42W.uW_fixed
