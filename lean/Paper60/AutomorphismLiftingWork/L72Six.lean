import Paper60.AutomorphismLiftingWork.L72Genus
import Paper60.AutomorphismLiftingWork.L36Six

/-! # An order-six modular automorphism of `X_Δ(72)` fixing the cusp `0`

`M = (1 0; 12 1) ∈ SL₂(ℤ)` is the parabolic element fixing `0`; it is the Fricke conjugate of
`z ↦ z - 1/6` (`h = 6` in Table 1).  For `h = (a b; c d) ∈ Γ_Δ(72)`,
`M h M⁻¹ = (a - 12b, b; c + 12(a - d) - 144b, d + 12b)`, and `12 (a - d) ≡ 0 mod 72` because
`a d ≡ 1` and `d ≡ ±1 mod 12`; so `M` normalizes `Γ_Δ(72)` (`Δ = {±1 mod 12}`).  Its powers
`M^k = (1 0; 12k 1)` lie in `Γ_Δ(72)` exactly when `6 ∣ k`, so `M` induces a modular automorphism
of exact order six.  It fixes the cusp `S ∞ = 0`, as `M S = S T⁻¹²`.

The generic power lemmas `L36.normalizerAut_pow` etc. are reused. -/

namespace Paper60.L72

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint

noncomputable section

/-- The parabolic element fixing `0`. -/
def Mmat : SL(2, ℤ) := ⟨!![1, 0; 12, 1], by norm_num [Matrix.det_fin_two]⟩

theorem coe_Mmat : (Mmat : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 12, 1] := rfl

theorem Mmat_pow (k : ℕ) : ((Mmat ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; 12 * (k : ℤ), 1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, coe_mul, ih, coe_Mmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem Mmat_pow_10 (k : ℕ) : (Mmat ^ k : SL(2, ℤ)) 1 0 = 12 * k := by
  have := congrFun (congrFun (Mmat_pow k) 1) 0
  simpa using this

theorem Mmat_pow_11 (k : ℕ) : (Mmat ^ k : SL(2, ℤ)) 1 1 = 1 := by
  have := congrFun (congrFun (Mmat_pow k) 1) 1
  simpa using this

theorem coe_Mmat_inv : ((Mmat⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -12, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_Mmat, Matrix.adjugate_fin_two_of]
  simp

theorem conj10 (h : SL(2, ℤ)) :
    (Mmat * h * Mmat⁻¹) 1 0 = 12 * h 0 0 - 144 * h 0 1 + h 1 0 - 12 * h 1 1 := by
  have := congrFun (congrFun (L36.conj_coe Mmat Mmat⁻¹ h) 1) 0
  rw [coe_Mmat, coe_Mmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp
  ring

theorem conj11 (h : SL(2, ℤ)) : (Mmat * h * Mmat⁻¹) 1 1 = 12 * h 0 1 + h 1 1 := by
  have := congrFun (congrFun (L36.conj_coe Mmat Mmat⁻¹ h) 1) 1
  rw [coe_Mmat, coe_Mmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp

theorem conj10' (h : SL(2, ℤ)) :
    (Mmat⁻¹ * h * Mmat) 1 0 = -12 * h 0 0 - 144 * h 0 1 + h 1 0 + 12 * h 1 1 := by
  have := congrFun (congrFun (L36.conj_coe Mmat⁻¹ Mmat h) 1) 0
  rw [coe_Mmat, coe_Mmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp
  ring

theorem conj11' (h : SL(2, ℤ)) : (Mmat⁻¹ * h * Mmat) 1 1 = -12 * h 0 1 + h 1 1 := by
  have := congrFun (congrFun (L36.conj_coe Mmat⁻¹ Mmat h) 1) 1
  rw [coe_Mmat, coe_Mmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp

/-- Conjugation by `M^{±1}` preserves `Γ_Δ(72)`. -/
theorem conj_mem {h : SL(2, ℤ)} (hh : h ∈ H) :
    Mmat * h * Mmat⁻¹ ∈ H ∧ Mmat⁻¹ * h * Mmat ∈ H := by
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 72) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 72) * ((h 1 1 : ℤ) : ZMod 72) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 72) * h0
  have check1 : ∀ d ∈ S72, ∀ a : ZMod 72, a * d = 1 → 12 * a - 12 * d = 0 := by
    decide +kernel
  have check2 : ∀ d ∈ S72, ∀ b : ZMod 72, 12 * b + d ∈ S72 ∧ -12 * b + d ∈ S72 := by
    decide +kernel
  have h144 : (144 : ZMod 72) = 0 := by decide
  have e1 := check1 _ h1 _ had
  obtain ⟨e2, e3⟩ := check2 _ h1 ((h 0 1 : ℤ) : ZMod 72)
  constructor
  · rw [mem_H_iff, conj10, conj11]
    push_cast
    exact ⟨by linear_combination e1 + h0 - ((h 0 1 : ℤ) : ZMod 72) * h144, e2⟩
  · rw [mem_H_iff, conj10', conj11']
    push_cast
    exact ⟨by linear_combination -e1 + h0 - ((h 0 1 : ℤ) : ZMod 72) * h144, e3⟩

theorem Mmat_mem_normalizer : Mmat ∈ Subgroup.normalizer (H : Set SL(2, ℤ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

theorem piM_mem : sl2zToPSL2R Mmat ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  Subgroup.le_normalizer_map sl2zToPSL2R (Subgroup.mem_map_of_mem _ Mmat_mem_normalizer)

abbrev gM : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨sl2zToPSL2R Mmat, piM_mem⟩

/-- The modular automorphism induced by `M`. -/
def tAut : Analytic.Aut H := Analytic.normalizerAut gM

theorem tAut_isModular : Analytic.IsModular tAut := Analytic.normalizerAut_isModular gM

theorem tAut_pow_eq_one_iff (k : ℕ) : tAut ^ k = 1 ↔ Mmat ^ k ∈ H := by
  rw [tAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  change sl2zToPSL2R Mmat ^ k ∈ HR ↔ _
  rw [← map_pow]
  exact ⟨mem_of_map_mem, Subgroup.mem_map_of_mem _⟩

theorem Mmat_pow_mem_iff (k : ℕ) :
    Mmat ^ k ∈ H ↔ ((12 * (k : ℤ) : ℤ) : ZMod 72) = 0 ∧ ((1 : ℤ) : ZMod 72) ∈ S72 := by
  rw [mem_H_iff, Mmat_pow_10, Mmat_pow_11]

/-- **`M` has order six modulo `Γ_Δ(72)`.** -/
theorem orderOf_tAut : orderOf tAut = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(tAut_pow_eq_one_iff 6).mpr ((Mmat_pow_mem_iff 6).mpr (by decide)), ?_⟩
  intro m hm hm0
  rw [Ne, tAut_pow_eq_one_iff, Mmat_pow_mem_iff]
  interval_cases m <;> decide

/-! ### The fixed cusp -/

def gam0 : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

def Tm12 : SL(2, ℤ) := ⟨!![1, -12; 0, 1], by norm_num [Matrix.det_fin_two]⟩

theorem coe_gam0 : (gam0 : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl

theorem coe_Tm12 : (Tm12 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -12; 0, 1] := rfl

theorem Mmat_gam0 : Mmat * gam0 = gam0 * Tm12 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_Mmat, coe_gam0,
    coe_Tm12, Matrix.mul_fin_two, Matrix.mul_fin_two]
  norm_num

theorem Tm12_smul_infty : sl2zToPSL2R Tm12 • (∞ : OnePoint ℝ) = ∞ := by
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff,
    Matrix.SpecialLinearGroup.map_apply_coe, coe_Tm12]
  simp

/-- The cusp `0` of `X_Δ(72)`. -/
abbrev x0 : Analytic.Curve H := Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z gam0)

/-- **`M` fixes the cusp `0`.** -/
theorem tAut_x0 : tAut x0 = x0 := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z gam0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change sl2zToPSL2R Mmat • (sl2zToPSL2R gam0 • (∞ : OnePoint ℝ)) = sl2zToPSL2R gam0 • ∞
  rw [smul_smul, ← map_mul, Mmat_gam0, map_mul, mul_smul, Tm12_smul_infty]

end

end Paper60.L72

#print axioms Paper60.L72.orderOf_tAut
#print axioms Paper60.L72.tAut_x0
