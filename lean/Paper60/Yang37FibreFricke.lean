import Paper60.Yang37Fibre
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation

/-! # Fricke and the marked cusps at level 37

The normalized matrix is the same as `Fricke37.wSL` in Gamma0ThirtySevenExceptional.
The calculation here is independent of the automorphism counts. It works on every
intermediate compact quotient at this level.
-/

namespace Paper60.Yang37

open TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open ClaudeWork.DescentModular
open scoped MatrixGroups OnePoint

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The determinant-one representative of `z ↦ -1/(37z)`. -/
def frickeSL : SL(2, ℝ) :=
  ⟨!![0, -(Real.sqrt 37)⁻¹; Real.sqrt 37, 0], by
    have h : Real.sqrt 37 ≠ 0 := by positivity
    simp [Matrix.det_fin_two, h]⟩

def frickeP : PSL(2, ℝ) := QuotientGroup.mk frickeSL

private theorem frickeP_sq : frickeP * frickeP = 1 := by
  have hs : Real.sqrt 37 ≠ 0 := by positivity
  have h : frickeSL * frickeSL = -1 := by
    apply Subtype.ext
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frickeSL, Matrix.mul_apply, Fin.sum_univ_two, hs]
  rw [frickeP, ← QuotientGroup.mk_mul, h]
  exact (QuotientGroup.eq_one_iff _).mpr
    (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))

private theorem fricke_mul (γ : Gamma0 37) :
    frickeSL * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ)) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (frickeConjSL γ) * frickeSL := by
  have hs : Real.sqrt 37 ≠ 0 := by positivity
  have hs2 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have he : (frickeSL : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt 37)⁻¹ • (frickeGL ℝ 37 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [frickeSL, coe_frickeGL]
    field_simp
    exact hs2
  have hf := congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ)) (frickeGL_mul_mapGL ℝ γ)
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul] at hf
  apply Subtype.ext
  rw [coe_mul, coe_mul, he, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg ((Real.sqrt 37)⁻¹ • ·) hf

private theorem fricke_conjugates (D : Subgroup (ZMod 37)ˣ) {x : PSL(2, ℝ)}
    (hx : x ∈ Analytic.projectiveGroup (gammaDelta 37 D)) :
    frickeP * x * frickeP⁻¹ ∈ Analytic.projectiveGroup (gammaDelta 37 D) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hx
  let δ : Gamma0 37 := ⟨γ, gammaDelta_le_gamma0 _ _ hγ⟩
  have hδ : gamma0UnitMap 37 δ ∈ D := by
    rw [← Subgroup.mem_comap, ← Level37.gammaDelta_subgroupOf]
    exact hγ
  have hk : gamma0UnitMap 37 (frickeConjGamma0 δ) ∈ D := by
    rw [show gamma0UnitMap 37 (frickeConjGamma0 δ) = (gamma0UnitMap 37 δ)⁻¹
        from toHomUnits_gamma0Map_frickeConjGamma0_eq_inv δ]
    exact D.inv_mem hδ
  rw [← Subgroup.mem_comap, ← Level37.gammaDelta_subgroupOf] at hk
  refine Subgroup.mem_map.mpr ⟨frickeConjSL δ, hk, ?_⟩
  apply eq_mul_inv_of_mul_eq
  rw [sl2zToPSL2R_apply, sl2zToPSL2R_apply, frickeP, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← fricke_mul]

theorem fricke_normalizes (D : Subgroup (ZMod 37)ˣ) :
    frickeP ∈ Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 37 D) : Set PSL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fricke_conjugates D, fun hx ↦ ?_⟩
  have h := fricke_conjugates D hx
  rw [← mul_assoc, ← mul_assoc, frickeP_sq, one_mul, mul_assoc, ← mul_inv_rev,
    frickeP_sq, inv_one, mul_one] at h
  exact h

/-- The actual Fricke automorphism of the compact quotient. -/
def frickeAut (D : Subgroup (ZMod 37)ˣ) : Analytic.Aut (gammaDelta 37 D) :=
  Analytic.normalizerAut ⟨frickeP, fricke_normalizes D⟩

theorem fricke_boundary (i : I) :
    frickeP • (sl2zToPSL2R (cuspMatrix .infinity i) • (∞ : OnePoint ℝ)) =
      sl2zToPSL2R (cuspMatrix .zero i) • ∞ := by
  rw [← inv_smul_eq_iff, smul_smul, smul_smul, frickeP, sl2zToPSL2R_apply,
    sl2zToPSL2R_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
  have hs : Real.sqrt 37 ≠ 0 := by positivity
  have hs2 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  rw [coe_mul, coe_mul, coe_inv, Matrix.adjugate_fin_two,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.map_apply_coe]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cuspMatrix, frickeSL]
  field_simp
  rw [hs2]
  ring

theorem fricke_marked (D : Subgroup (ZMod 37)ˣ) (i : I) :
    frickeAut D (marked D .infinity i) = marked D .zero i := by
  change Subgroup.compactifiedQuotientConj
    (Subgroup.conjAct_pointwise_smul_eq_self (fricke_normalizes D)) (marked D .infinity i) = _
  rw [marked, marked, Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  exact fricke_boundary i

theorem fricke_forget (x : Analytic.Curve (gammaDelta 37 (NormalizerLean.pmOne 37))) :
    forget pmOne_le_delta37 (frickeAut (NormalizerLean.pmOne 37) x) =
      frickeAut delta37 (forget pmOne_le_delta37 x) :=
  Subgroup.compactifiedQuotientMap_compactifiedQuotientConj
    (Subgroup.conjAct_pointwise_smul_eq_self (fricke_normalizes (NormalizerLean.pmOne 37)))
    (Subgroup.conjAct_pointwise_smul_eq_self (fricke_normalizes delta37))
    (projectiveGroup_mono pmOne_le_delta37) (projectiveGroup_mono pmOne_le_delta37) x

theorem fricke_marked_zero (D : Subgroup (ZMod 37)ˣ) (i : I) :
    frickeAut D (marked D .zero i) = marked D .infinity i := by
  change Subgroup.compactifiedQuotientConj
    (Subgroup.conjAct_pointwise_smul_eq_self (fricke_normalizes D)) (marked D .zero i) = _
  rw [marked, marked, Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change frickeP • (sl2zToPSL2R (cuspMatrix .zero i) • (∞ : OnePoint ℝ)) =
    sl2zToPSL2R (cuspMatrix .infinity i) • ∞
  rw [← fricke_boundary, smul_smul, frickeP_sq, one_smul]

open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

theorem fricke_markedDifference (b : Bool) :
    WeilDivisor.pushforward (frickeAut delta37) (markedDifference .zero b) =
      markedDifference .infinity b := by
  simp only [markedDifference, map_sub, WeilDivisor.pushforward_ofPoint,
    downstairs, fricke_marked_zero]

theorem fricke_pullback_difference (b : Bool) :
    WeilDivisor.pushforward (frickeAut (NormalizerLean.pmOne 37))
      (divisorPullback (forget pmOne_le_delta37) (markedDifference .zero b)) =
    divisorPullback (forget pmOne_le_delta37) (markedDifference .infinity b) := by
  simp only [pullback_difference, orbitPoints, Finset.sum_map, map_sub, map_sum,
    Function.Embedding.coeFn_mk, WeilDivisor.pushforward_ofPoint, upstairs, fricke_marked_zero]

/-- Pull back a marked zero-cusp difference along the actual compact map and apply
the Fricke involution. Its retained Fourier-side rows are the finite Yang vector. -/
theorem fricke_pullback_coordinates (b : Bool) :
    rowCoordinates .infinity (WeilDivisor.pushforward (frickeAut (NormalizerLean.pmOne 37))
      (divisorPullback (forget pmOne_le_delta37) (markedDifference .zero b))) =
    difference b := by
  rw [fricke_pullback_difference, pullback_coordinates]

end
end Paper60.Yang37
