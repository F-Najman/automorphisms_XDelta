import Paper60.OpusFour.Table2Tgap
import Paper60.ClaudeWork.DescentCorollaries
import Paper60.NearHurwitzWork.Exclude

/-! # Table 2, row 2: `X_Δ(75)` has exactly 120 automorphisms, all modular

`Δ = ⟨−1, 4⟩` is the group of units `≡ ±1 (mod 5)` (`Table2Row2.S`), so `τ ↦ 5τ` conjugates
`Γ_Δ(75)` to `Γ₀(3) ∩ ±Γ(5)`. The elliptic element `(1/√3)·[[3, −1], [3, 0]]` of order six of
`Γ₀(3)⁺` normalizes the latter. Pulled back, `g = (1/√3)·[[3, −1/5], [15, 0]]` normalizes
`Γ_Δ(75)`: for `γ = [[a, b], [75c₁, d]]` with `a = d + 5e`,

* `g γ g⁻¹ = [[d − 15b, e − c₁ + 3b], [−75b, a + 15b]]`,
* `g⁻¹ γ g = [[d + 15c₁, −c₁], [75(3c₁ − e − b), a − 15c₁]]` (`conj_eq`, `conj_inv_eq`).

The induced automorphism `u` fixes the image of `τ₀ = (3 + i√3)/30` (`u_fixed`) and has order
six (`orderOf_u`: `g⁶ = −1`, while `g⁻²` has an entry `1/5` and `g⁻³` an entry `−√3`).

`X_Δ(75)` has genus 9 and `#Aut ∈ {120, 240}` (`OpusFour.table2_row2_candidates`). At order 240,
Riemann–Hurwitz forces the signature `(0; 2, 3, 10)` (`triple_240_16`), and an automorphism of
order 6 with a fixed point is impossible (`NearHurwitzWork.card_ne_of_fixed`). Hence
`table2_row2_full`: genus 9, exactly 120 automorphisms, all modular. -/

namespace Paper60.OpusBases.T2Row2

open TauCeti TauCeti.RiemannSurface MeromorphicFunction CongruenceSubgroup
open Paper60.Analytic Paper60.OpusFour.Table2Row2 Paper60.NearHurwitzWork
open scoped MatrixGroups UpperHalfPlane Manifold

noncomputable section

abbrev pr := Paper60.ClaudeWork.DescentCorollaries.projSL
abbrev X := Analytic.Curve H

local instance : CompactSpace X := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X := H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem s3ne : Real.sqrt 3 ≠ 0 := by positivity

/-- The matrix `(1/√3)·[[3, −1/5], [15, 0]]`. -/
def gMat : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 3)⁻¹ • !![3, -1 / 5; 15, 0]

theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem gMat_det : gMat.det = 1 := by
  rw [gMat, Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin, inv_pow, sq3]
  norm_num

/-- The elliptic element of order six. -/
def g : SL(2, ℝ) := ⟨gMat, gMat_det⟩

/-- Its inverse `(1/√3)·[[0, 1/5], [−15, 3]]`. -/
def gInvMat : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 3)⁻¹ • !![0, 1 / 5; -15, 3]

theorem gInvMat_det : gInvMat.det = 1 := by
  rw [gInvMat, Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin, inv_pow, sq3]
  norm_num

def gInv : SL(2, ℝ) := ⟨gInvMat, gInvMat_det⟩

theorem g_mul_gInv : g * gInv = 1 := by
  have h3 := s3
  have h0 := s3ne
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [g, gInv, gMat, gInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith

theorem g_inv : g⁻¹ = gInv := (eq_inv_of_mul_eq_one_right g_mul_gInv).symm

/-- The real image of an integral matrix. -/
abbrev toR (γ : SL(2, ℤ)) : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ

theorem coe_toR (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := rfl

/-! ### Residues -/

theorem S_inv : ∀ x y : ZMod 75, x * y = 1 → y ∈ S → x ∈ S := by decide +kernel
theorem S_add : ∀ x y : ZMod 75, x ∈ S → x + 15 * y ∈ S := by decide +kernel
theorem S_mod5 : ∀ x ∈ S, (ZMod.castHom (by norm_num : 5 ∣ 75) (ZMod 5) x = 1 ∨
    ZMod.castHom (by norm_num : 5 ∣ 75) (ZMod 5) x = -1) := by decide +kernel

/-- The entries of `γ ∈ Γ_Δ(75)`: `c = 75 c₁`, `a = d + 5e`, residue of `a` in `S`. -/
theorem entries {γ : SL(2, ℤ)} (hγ : γ ∈ H) :
    ∃ c₁ e : ℤ, γ 1 0 = 75 * c₁ ∧ γ 0 0 = γ 1 1 + 5 * e ∧ ((γ 0 0 : ℤ) : ZMod 75) ∈ S := by
  obtain ⟨h0, h1⟩ := (mem_H_iff γ).mp hγ
  obtain ⟨c₁, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 75).mp h0
  push_cast at hc
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have had : ((γ 0 0 : ℤ) : ZMod 75) * ((γ 1 1 : ℤ) : ZMod 75) = 1 := by
    have h := congrArg (fun z : ℤ ↦ (z : ZMod 75)) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at h
    rw [h0, mul_zero, sub_zero] at h
    exact h
  have ha := S_inv _ _ had h1
  have h5 : (((γ 0 0 - γ 1 1 : ℤ)) : ZMod 5) = 0 := by
    have hd := S_mod5 _ h1
    have hm := congrArg (ZMod.castHom (by norm_num : 5 ∣ 75) (ZMod 5)) had
    simp only [map_mul, map_one, map_intCast] at hm hd
    push_cast
    rcases hd with hd | hd <;> rw [hd] at hm ⊢
    · linear_combination hm
    · linear_combination (-1 : ZMod 5) * hm
  obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5
  push_cast at he
  exact ⟨c₁, e, hc, by linarith, ha⟩

/-! ### `g` normalizes `Γ_Δ(75)` -/

theorem conj_mem {h : SL(2, ℝ)} (hh : h ∈ gammaDeltaReal 75 Da) :
    g * h * g⁻¹ ∈ gammaDeltaReal 75 Da := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hh
  obtain ⟨c₁, e, hc, ha, haS⟩ := entries hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  let m : Matrix (Fin 2) (Fin 2) ℤ :=
    !![γ 1 1 - 15 * γ 0 1, e - c₁ + 3 * γ 0 1; -75 * γ 0 1, γ 0 0 + 15 * γ 0 1]
  have hm : m.det = 1 := by
    rw [Matrix.det_fin_two_of]
    rw [hc] at hdet
    linear_combination hdet + (-15 * γ 0 1) * ha
  let γ' : SL(2, ℤ) := ⟨m, hm⟩
  have hγ' : γ' ∈ H := by
    rw [mem_H_iff]
    refine ⟨?_, ?_⟩
    · change ((-75 * γ 0 1 : ℤ) : ZMod 75) = 0
      push_cast
      rw [show (75 : ZMod 75) = 0 from rfl]
      ring
    · change ((γ 0 0 + 15 * γ 0 1 : ℤ) : ZMod 75) ∈ S
      push_cast
      exact S_add _ _ haS
  refine Subgroup.mem_map.mpr ⟨γ', hγ', ?_⟩
  have h3 := s3
  have h0 := s3ne
  have hcR : ((γ 1 0 : ℤ) : ℝ) = 75 * c₁ := by exact_mod_cast hc
  have haR : ((γ 0 0 : ℤ) : ℝ) = γ 1 1 + 5 * e := by exact_mod_cast ha
  rw [g_inv]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  change ((m i j : ℤ) : ℝ) = _
  fin_cases i <;> fin_cases j <;>
    simp [m, g, gInv, gMat, gInvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, Matrix.map_apply, hcR, haR] <;>
    field_simp <;> (try rw [sq3]) <;> ring

theorem conj_inv_mem {h : SL(2, ℝ)} (hh : h ∈ gammaDeltaReal 75 Da) :
    g⁻¹ * h * g ∈ gammaDeltaReal 75 Da := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hh
  obtain ⟨c₁, e, hc, ha, haS⟩ := entries hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  let m : Matrix (Fin 2) (Fin 2) ℤ :=
    !![γ 1 1 + 15 * c₁, -c₁; 75 * (3 * c₁ - e - γ 0 1), γ 0 0 - 15 * c₁]
  have hm : m.det = 1 := by
    rw [Matrix.det_fin_two_of]
    rw [hc] at hdet
    linear_combination hdet + (15 * c₁) * ha
  let γ' : SL(2, ℤ) := ⟨m, hm⟩
  have hγ' : γ' ∈ H := by
    rw [mem_H_iff]
    refine ⟨?_, ?_⟩
    · change ((75 * (3 * c₁ - e - γ 0 1) : ℤ) : ZMod 75) = 0
      push_cast
      rw [show (75 : ZMod 75) = 0 from rfl]
      ring
    · change ((γ 0 0 - 15 * c₁ : ℤ) : ZMod 75) ∈ S
      have := S_add _ (-(c₁ : ZMod 75)) haS
      push_cast
      rwa [mul_neg, ← sub_eq_add_neg] at this
  refine Subgroup.mem_map.mpr ⟨γ', hγ', ?_⟩
  have h3 := s3
  have h0 := s3ne
  have hcR : ((γ 1 0 : ℤ) : ℝ) = 75 * c₁ := by exact_mod_cast hc
  have haR : ((γ 0 0 : ℤ) : ℝ) = γ 1 1 + 5 * e := by exact_mod_cast ha
  rw [g_inv]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  change ((m i j : ℤ) : ℝ) = _
  fin_cases i <;> fin_cases j <;>
    simp [m, g, gInv, gMat, gInvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, Matrix.map_apply, hcR, haR] <;>
    field_simp <;> (try rw [sq3]) <;> ring

theorem g_mem : g ∈ Subgroup.normalizer (gammaDeltaReal 75 Da : Set SL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ conj_mem hh, fun hh ↦ ?_⟩
  have := conj_inv_mem hh
  simpa [mul_assoc] using this

/-- The normalizing element in `PSL₂(ℝ)`. -/
def gN : Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨pr g, Paper60.ClaudeWork.DescentCorollaries.proj_mem_normalizer 75 Da g g_mem⟩

/-- **The modular automorphism of order six.** -/
def u : Aut H := normalizerAut gN

/-! ### Powers -/

abbrev NH := Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ))

theorem nA_one : normalizerAut (H := H) (1 : NH) = 1 := by
  apply Diffeomorph.ext
  intro x
  have hD := Subgroup.conjAct_pointwise_smul_eq_self (1 : NH).property
  change Subgroup.compactifiedQuotientConj hD x = x
  rw [Subgroup.compactifiedQuotientConj_of_mem (projectiveGroup H).one_mem hD]
  rfl

theorem nA_mul (a b : NH) :
    normalizerAut (H := H) (a * b) = normalizerAut (H := H) a * normalizerAut (H := H) b := by
  apply Diffeomorph.ext
  intro x
  have ha := Subgroup.conjAct_pointwise_smul_eq_self a.2
  have hb := Subgroup.conjAct_pointwise_smul_eq_self b.2
  have hab := Subgroup.conjAct_pointwise_smul_eq_self (a * b).2
  change Subgroup.compactifiedQuotientConj hab x =
    Subgroup.compactifiedQuotientConj ha (Subgroup.compactifiedQuotientConj hb x)
  rw [← Subgroup.compactifiedQuotientConj_comp hb ha]
  rfl

theorem nA_pow (a : NH) (n : ℕ) :
    normalizerAut (H := H) (a ^ n) = (normalizerAut (H := H) a) ^ n := by
  induction n with
  | zero => simp [nA_one]
  | succ n ih => rw [pow_succ, nA_mul, ih, pow_succ]

/-- `g² = [[2, −1/5], [15, −1]]`. -/
def G2 : SL(2, ℝ) := ⟨!![2, -1 / 5; 15, -1], by rw [Matrix.det_fin_two_of]; norm_num⟩

theorem g_sq : g ^ 2 = G2 := by
  have h3 := s3
  have h0 := s3ne
  ext i j
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [g, G2, gMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> (try rw [sq3]) <;>
    ring

theorem G2_cube : G2 ^ 3 = -1 := by
  ext i j
  rw [pow_succ, pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_neg]
  fin_cases i <;> fin_cases j <;> simp [G2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `g³ = (1/√3)·[[3, −2/5], [30, −3]]`, whose first entry is `√3`. -/
theorem g_cube_00 : ((g ^ 3 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.sqrt 3 := by
  have h3 := s3
  have h0 := s3ne
  rw [pow_succ, g_sq, Matrix.SpecialLinearGroup.coe_mul]
  simp [g, G2, gMat, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  nlinarith

theorem gN_pow6 : gN ^ 6 = 1 := by
  apply Subtype.ext
  change (pr g) ^ 6 = 1
  rw [← map_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, g_sq, G2_cube]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.mem_center_iff.mpr fun h ↦ by simp

/-- An element of the projective group is `±` an integral matrix. -/
theorem eq_pm_of_mem {s : SL(2, ℝ)} (hs : pr s ∈ projectiveGroup H) :
    ∃ γ : SL(2, ℤ), s = toR γ ∨ s = -toR γ := by
  rw [← Paper60.ClaudeWork.DescentCorollaries.map_gammaDeltaReal] at hs
  obtain ⟨h', hh', he⟩ := Subgroup.mem_map.mp hs
  obtain ⟨γ, -, rfl⟩ := Subgroup.mem_map.mp hh'
  have hc := QuotientGroup.eq.mp he
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with h1 | h1
  · exact ⟨γ, Or.inl (eq_of_inv_mul_eq_one h1).symm⟩
  · refine ⟨γ, Or.inr ?_⟩
    have h1' : (toR γ)⁻¹ * s = -1 := h1
    rw [← mul_neg_one, ← h1', mul_inv_cancel_left]

theorem u_pow_ne_one_of {n : ℕ} {s : SL(2, ℝ)} (hs : pr s = ((gN ^ n : NH) : PSL(2, ℝ)))
    (hnot : ∀ γ : SL(2, ℤ), s ≠ toR γ ∧ s ≠ -toR γ) : u ^ n ≠ 1 := by
  intro h
  rw [u, ← nA_pow, ← nA_one, normalizerAut_eq_iff, QuotientGroup.eq] at h
  change ((gN ^ n : NH) : PSL(2, ℝ))⁻¹ * 1 ∈ projectiveGroup H at h
  rw [mul_one, ← hs, ← map_inv] at h
  obtain ⟨γ, hγ⟩ := eq_pm_of_mem h
  have hs' : s = (toR γ)⁻¹ ∨ s = -(toR γ)⁻¹ := by
    rcases hγ with e | e
    · left; rw [← e, inv_inv]
    · right; rw [neg_inv, ← e, inv_inv]
  have hinv : (toR γ)⁻¹ = toR γ⁻¹ := (map_inv _ γ).symm
  rcases hs' with e | e
  · exact (hnot γ⁻¹).1 (by rw [e, hinv])
  · exact (hnot γ⁻¹).2 (by rw [e, hinv])

theorem u_sq_ne_one : u ^ 2 ≠ 1 := by
  refine u_pow_ne_one_of (s := G2) (by rw [← g_sq]; rfl) fun γ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · have h := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) e
    simp [G2, coe_toR] at h
    have h' : (5 : ℝ) * (γ 0 1 : ℝ) = -1 := by rw [← h]; norm_num
    have h'' : (5 : ℤ) * γ 0 1 = -1 := by exact_mod_cast h'
    omega
  · have h := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) e
    simp [G2, coe_toR, Matrix.SpecialLinearGroup.coe_neg] at h
    have h' : (5 : ℝ) * (γ 0 1 : ℝ) = 1 := by linear_combination 5 * h
    have h'' : (5 : ℤ) * γ 0 1 = 1 := by exact_mod_cast h'
    omega

theorem no_sq_three (k : ℤ) : k ^ 2 ≠ 3 := by
  intro h
  have h1 : k ≤ 1 := by nlinarith
  have h2 : -1 ≤ k := by nlinarith
  interval_cases k <;> simp_all

theorem u_cube_ne_one : u ^ 3 ≠ 1 := by
  refine u_pow_ne_one_of (s := g ^ 3) (by rfl) fun γ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · have h := g_cube_00
    rw [e, coe_toR] at h
    have h' : ((γ 0 0 : ℤ) : ℝ) ^ 2 = 3 := by rw [h]; exact sq3
    exact no_sq_three _ (by exact_mod_cast h')
  · have h := g_cube_00
    rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, coe_toR] at h
    have h' : ((γ 0 0 : ℤ) : ℝ) ^ 2 = 3 := by
      have : ((γ 0 0 : ℤ) : ℝ) = -Real.sqrt 3 := by linarith
      rw [this, neg_sq]; exact sq3
    exact no_sq_three _ (by exact_mod_cast h')

theorem u_pow6 : u ^ 6 = 1 := by
  rw [u, ← nA_pow, gN_pow6, nA_one]

theorem orderOf_u : orderOf u = 6 := by
  have hd : orderOf u ∣ 6 := orderOf_dvd_of_pow_eq_one u_pow6
  have hp := pow_orderOf_eq_one u
  obtain ⟨k, hk⟩ : ∃ k, orderOf u = k := ⟨_, rfl⟩
  rw [hk] at hd hp
  have hk6 := Nat.le_of_dvd (by norm_num) hd
  interval_cases k
  · norm_num at hd
  · exact absurd (by rw [pow_one] at hp; rw [hp, one_pow]) u_sq_ne_one
  · exact absurd hp u_sq_ne_one
  · exact absurd hp u_cube_ne_one
  · norm_num at hd
  · norm_num at hd
  · exact hk

/-! ### The fixed point `τ₀ = (3 + i√3)/30` -/

def τ₀ : ℍ := ⟨(3 + Real.sqrt 3 * Complex.I) / 30, by simp⟩

theorem g_smul_τ₀ : g • τ₀ = τ₀ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, sq3]; norm_num
  have hs0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s3ne
  have hτ : (τ₀ : ℂ) = (3 + (Real.sqrt 3 : ℂ) * Complex.I) / 30 := rfl
  have key : 15 * (τ₀ : ℂ) ^ 2 - 3 * τ₀ + 1 / 5 = 0 := by
    rw [hτ]
    linear_combination (Complex.I ^ 2 / 60) * hs + (1 / 20 : ℂ) * Complex.I_sq
  have hτ0 : (τ₀ : ℂ) ≠ 0 := τ₀.ne_zero
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change ((gMat 0 0 : ℝ) * (τ₀ : ℂ) + (gMat 0 1 : ℝ)) / ((gMat 1 0 : ℝ) * (τ₀ : ℂ) + (gMat 1 1 : ℝ)) =
    (τ₀ : ℂ)
  simp only [gMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero]
  rw [div_eq_iff (by simp [hs0, hτ0])]
  field_simp
  linear_combination (-(5 : ℂ)) * (τ₀ : ℂ) ^ 0 * key

/-- The image of `τ₀` in `X_Δ(75)`. -/
def x₀ : X := Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' τ₀)

theorem u_fixed : u x₀ = x₀ := by
  change Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' ((pr g : PSL(2, ℝ)) • τ₀)) = x₀
  have : (pr g : PSL(2, ℝ)) • τ₀ = g • τ₀ := rfl
  rw [this, g_smul_τ₀]
  rfl

/-! ### The exclusion of 240 -/

def D240 : List ℕ := [2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240]

theorem mem_D240 : ∀ x, 2 ≤ x → x ∣ 240 → x ∈ D240 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_240_16 : ∀ a ∈ D240, ∀ b ∈ D240, ∀ c ∈ D240,
    240 / a + 240 / b + 240 / c + 16 = 240 →
      a ∈ [2, 3, 10] ∧ b ∈ [2, 3, 10] ∧ c ∈ [2, 3, 10] := by
  decide +kernel

theorem k_genus : genus ℂ (MeromorphicFunction X) = 9 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_H)

instance finiteFieldAut : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus]; decide)

instance finiteAut : Finite (Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective

theorem card_ne_240 : Nat.card (Aut H) ≠ 240 := by
  rw [Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))]
  refine card_ne_of_fixed (X := X) [2, 3, 10] D240 mem_D240 triple_240_16 (by norm_num)
    (by norm_num) (by norm_num) (by rw [k_genus]; norm_num) u x₀ u_fixed
    (by rw [orderOf_u]; norm_num) ?_
  rw [orderOf_u]
  decide

/-- **Table 2, row 2: `X_Δ(75)` has genus nine and exactly 120 automorphisms, all modular.** -/
theorem table2_row2_full :
    Analytic.genus H = 9 ∧ Nat.card (Aut H) = 120 ∧ ∀ v : Aut H, IsModular v := by
  have hmem := Paper60.OpusFour.table2_row2_candidates
  have hc : Nat.card (Aut H) = 120 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact hmem.resolve_right card_ne_240
  have hm : Nat.card {v : Aut H // IsModular v} = 120 :=
    Paper60.OpusFour.table2_modularAutomorphisms (2 : Fin 28)
  refine ⟨genus_H, hc, fun v ↦ ?_⟩
  by_contra hv
  have h := Finite.card_subtype_lt (p := IsModular) hv
  omega

end

end Paper60.OpusBases.T2Row2

#print axioms Paper60.OpusBases.T2Row2.g_mem
#print axioms Paper60.OpusBases.T2Row2.orderOf_u
#print axioms Paper60.OpusBases.T2Row2.u_fixed
#print axioms Paper60.OpusBases.T2Row2.card_ne_240
#print axioms Paper60.OpusBases.T2Row2.table2_row2_full
