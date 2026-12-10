import Paper60.AutomorphismLiftingWork.L36Genus
import Paper60.ModularAutomorphisms

/-! # An order-six modular automorphism of `X_Δ(36)` fixing the cusp `1/2`

`N = (-5 3; -12 7) ∈ SL₂(ℤ)` is the parabolic element `1 + 3 (-2 1; -4 2)` fixing `1/2`.  It
normalizes `Γ_Δ(36)` (`Δ = ⟨-1, 23⟩`), and `N^k = (1 - 6k, 3k; -12k, 1 + 6k)` lies in `Γ_Δ(36)`
exactly when `6 ∣ k` (for `k < 6`).  So `N` induces a modular automorphism of exact order six
of `X_Δ(36)`, and it fixes the cusp `γ₀ ∞ = 1/2`, `γ₀ = (1 0; 2 1)`, as `N γ₀ = γ₀ T³`.

The power lemmas `normalizerAut_mul`, `normalizerAut_one`, `normalizerAut_pow` hold for every
`H` and are reusable. -/

namespace Paper60.L36

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint

noncomputable section

section Generic

variable {Γ : Subgroup SL(2, ℤ)}

theorem normalizerAut_mul
    (a b : Subgroup.normalizer (Analytic.projectiveGroup Γ : Set PSL(2, ℝ))) :
    Analytic.normalizerAut (a * b) = Analytic.normalizerAut a * Analytic.normalizerAut b := by
  apply Diffeomorph.ext
  intro x
  change _ = Analytic.normalizerAut a (Analytic.normalizerAut b x)
  have h := Subgroup.CompactifiedQuotient.conjBiholomorph_trans
    (Subgroup.conjAct_pointwise_smul_eq_self b.property)
    (Subgroup.conjAct_pointwise_smul_eq_self a.property)
  exact (congrArg (fun f : Analytic.Aut Γ => f x) h).symm

theorem normalizerAut_one :
    Analytic.normalizerAut
      (1 : Subgroup.normalizer (Analytic.projectiveGroup Γ : Set PSL(2, ℝ))) = 1 := by
  apply Diffeomorph.ext
  intro x
  have h := Subgroup.CompactifiedQuotient.conjBiholomorph_one
    (Subgroup.conjAct_pointwise_smul_eq_self
      (1 : Subgroup.normalizer (Analytic.projectiveGroup Γ : Set PSL(2, ℝ))).property)
  exact congrArg (fun f : Analytic.Aut Γ => f x) h

theorem normalizerAut_pow
    (a : Subgroup.normalizer (Analytic.projectiveGroup Γ : Set PSL(2, ℝ))) (k : ℕ) :
    Analytic.normalizerAut (a ^ k) = Analytic.normalizerAut a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact normalizerAut_one
  | succ k ih => rw [pow_succ, normalizerAut_mul, ih, pow_succ]

end Generic

/-- The parabolic element fixing `1/2`. -/
def Nmat : SL(2, ℤ) := ⟨!![-5, 3; -12, 7], by norm_num [Matrix.det_fin_two]⟩

theorem coe_Nmat : (Nmat : Matrix (Fin 2) (Fin 2) ℤ) = !![-5, 3; -12, 7] := rfl

theorem Nmat_pow (k : ℕ) : ((Nmat ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1 - 6 * (k : ℤ), 3 * k; -12 * k, 1 + 6 * k] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, coe_mul, ih, coe_Nmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem Nmat_pow_10 (k : ℕ) : (Nmat ^ k : SL(2, ℤ)) 1 0 = -12 * k := by
  have := congrFun (congrFun (Nmat_pow k) 1) 0
  simpa using this

theorem Nmat_pow_11 (k : ℕ) : (Nmat ^ k : SL(2, ℤ)) 1 1 = 1 + 6 * k := by
  have := congrFun (congrFun (Nmat_pow k) 1) 1
  simpa using this

theorem coe_Nmat_inv : ((Nmat⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![7, -3; 12, -5] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_Nmat, Matrix.adjugate_fin_two_of, neg_neg]

theorem conj_coe (A B : SL(2, ℤ)) (h : SL(2, ℤ)) :
    ((A * h * B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (A : Matrix (Fin 2) (Fin 2) ℤ) * !![h 0 0, h 0 1; h 1 0, h 1 1] * (B : Matrix _ _ ℤ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.eta_fin_two (h : Matrix (Fin 2) (Fin 2) ℤ)]

theorem conj10 (h : SL(2, ℤ)) :
    (Nmat * h * Nmat⁻¹) 1 0 = -84 * h 0 0 - 144 * h 0 1 + 49 * h 1 0 + 84 * h 1 1 := by
  have := congrFun (congrFun (conj_coe Nmat Nmat⁻¹ h) 1) 0
  rw [coe_Nmat, coe_Nmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp
  ring

theorem conj11 (h : SL(2, ℤ)) :
    (Nmat * h * Nmat⁻¹) 1 1 = 36 * h 0 0 + 60 * h 0 1 - 21 * h 1 0 - 35 * h 1 1 := by
  have := congrFun (congrFun (conj_coe Nmat Nmat⁻¹ h) 1) 1
  rw [coe_Nmat, coe_Nmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp
  ring

theorem conj10' (h : SL(2, ℤ)) :
    (Nmat⁻¹ * h * Nmat) 1 0 = -60 * h 0 0 - 144 * h 0 1 + 25 * h 1 0 + 60 * h 1 1 := by
  have := congrFun (congrFun (conj_coe Nmat⁻¹ Nmat h) 1) 0
  rw [coe_Nmat, coe_Nmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp
  ring

theorem conj11' (h : SL(2, ℤ)) :
    (Nmat⁻¹ * h * Nmat) 1 1 = 36 * h 0 0 + 84 * h 0 1 - 15 * h 1 0 - 35 * h 1 1 := by
  have := congrFun (congrFun (conj_coe Nmat⁻¹ Nmat h) 1) 1
  rw [coe_Nmat, coe_Nmat_inv, Matrix.mul_fin_two, Matrix.mul_fin_two] at this
  rw [this]
  simp
  ring

/-- Conjugation by `N^{±1}` preserves `Γ_Δ(36)`. -/
theorem conj_mem {h : SL(2, ℤ)} (hh : h ∈ H) :
    Nmat * h * Nmat⁻¹ ∈ H ∧ Nmat⁻¹ * h * Nmat ∈ H := by
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 36) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 36) * ((h 1 1 : ℤ) : ZMod 36) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 36) * h0
  have check : ∀ d : ZMod 36, d ∈ S36 → ∀ a : ZMod 36, a * d = 1 → ∀ b : ZMod 36,
      (-84 * a - 144 * b + 84 * d = 0 ∧ 36 * a + 60 * b - 35 * d ∈ S36) ∧
      (-60 * a - 144 * b + 60 * d = 0 ∧ 36 * a + 84 * b - 35 * d ∈ S36) := by
    decide +kernel
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := check _ h1 _ had ((h 0 1 : ℤ) : ZMod 36)
  constructor
  · rw [mem_H_iff, conj10, conj11]
    push_cast
    refine ⟨by linear_combination e1 + 49 * h0, ?_⟩
    convert e2 using 2
    linear_combination (-21) * h0
  · rw [mem_H_iff, conj10', conj11']
    push_cast
    refine ⟨by linear_combination e3 + 25 * h0, ?_⟩
    convert e4 using 2
    linear_combination (-15) * h0

theorem Nmat_mem_normalizer : Nmat ∈ Subgroup.normalizer (H : Set SL(2, ℤ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

theorem piN_mem : sl2zToPSL2R Nmat ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  Subgroup.le_normalizer_map sl2zToPSL2R (Subgroup.mem_map_of_mem _ Nmat_mem_normalizer)

abbrev gN : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨sl2zToPSL2R Nmat, piN_mem⟩

/-- The modular automorphism induced by `N`. -/
def tAut : Analytic.Aut H := Analytic.normalizerAut gN

theorem tAut_isModular : Analytic.IsModular tAut := Analytic.normalizerAut_isModular gN

theorem tAut_pow_eq_one_iff (k : ℕ) : tAut ^ k = 1 ↔ Nmat ^ k ∈ H := by
  rw [tAut, ← normalizerAut_pow, ← normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  change sl2zToPSL2R Nmat ^ k ∈ HR ↔ _
  rw [← map_pow]
  exact ⟨mem_of_map_mem, Subgroup.mem_map_of_mem _⟩

theorem Nmat_pow_mem_iff (k : ℕ) :
    Nmat ^ k ∈ H ↔ ((-12 * (k : ℤ) : ℤ) : ZMod 36) = 0 ∧
      ((1 + 6 * (k : ℤ) : ℤ) : ZMod 36) ∈ S36 := by
  rw [mem_H_iff, Nmat_pow_10, Nmat_pow_11]

/-- **`N` has order six modulo `Γ_Δ(36)`.** -/
theorem orderOf_tAut : orderOf tAut = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(tAut_pow_eq_one_iff 6).mpr ((Nmat_pow_mem_iff 6).mpr (by decide)), ?_⟩
  intro m hm hm0
  rw [Ne, tAut_pow_eq_one_iff, Nmat_pow_mem_iff]
  interval_cases m <;> decide

/-! ### The fixed cusp -/

def gam0 : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by norm_num [Matrix.det_fin_two]⟩

def M3 : SL(2, ℤ) := ⟨!![1, 3; 0, 1], by norm_num [Matrix.det_fin_two]⟩

theorem coe_gam0 : (gam0 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := rfl

theorem coe_M3 : (M3 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 3; 0, 1] := rfl

theorem Nmat_gam0 : Nmat * gam0 = gam0 * M3 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_Nmat, coe_gam0,
    coe_M3, Matrix.mul_fin_two, Matrix.mul_fin_two]
  norm_num

theorem M3_smul_infty : sl2zToPSL2R M3 • (∞ : OnePoint ℝ) = ∞ := by
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff,
    Matrix.SpecialLinearGroup.map_apply_coe, coe_M3]
  simp

/-- The cusp `1/2` of `X_Δ(36)`. -/
abbrev x0 : Analytic.Curve H := Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z gam0)

/-- **`N` fixes the cusp `1/2`.** -/
theorem tAut_x0 : tAut x0 = x0 := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z gam0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change sl2zToPSL2R Nmat • (sl2zToPSL2R gam0 • (∞ : OnePoint ℝ)) = sl2zToPSL2R gam0 • ∞
  rw [smul_smul, ← map_mul, Nmat_gam0, map_mul, mul_smul, M3_smul_infty]

end

end Paper60.L36

#print axioms Paper60.L36.orderOf_tAut
#print axioms Paper60.L36.tAut_x0
