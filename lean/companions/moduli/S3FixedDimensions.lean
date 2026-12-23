import S3FixedPoints
import CMGeometric

/-! # The two dimensions in the proof of Corollary 3.4

The two integral operators add up to a nonzero scalar. On the rational
Tate module the image of the second is precisely the kernel of the
normalized first. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Fixed

open Paper60.OggHecke Paper60.OggPort Paper60.CMComparison Paper60.SectionSeven
open AlgebraicCurve ModularCurve AlgebraicGeometry
open scoped TensorProduct
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    (A : CMOperator Δ) (p : ℕ) [Fact p.Prime]

theorem complementary_projector :
    projector Δ p A.scale (complement A.scale A.op) = 1 - projector Δ p A.scale A.op := by
  have hn : (A.scale : ℚ_[p]) ≠ 0 := by exact_mod_cast A.nonzero
  rw [projector, complement, map_sub, map_zsmul, map_one, smul_sub,
    ← Int.cast_smul_eq_zsmul ℚ_[p], inv_smul_smul₀ hn]
  rfl

theorem nonCM_tate_image :
    LinearMap.ker (projector Δ p A.scale A.op) =
      LinearMap.range (extendedAction Δ p ℚ_[p] (complement A.scale A.op)) := by
  have hid := congrArg (tateAction Δ p) (show (complement A.scale A.op) *
    (complement A.scale A.op) = A.scale • (complement A.scale A.op) from A.other_identity)
  rw [map_mul, map_zsmul] at hid
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (A.rational_projector p).2.1, ← complementary_projector A p]
  exact (projector_of_integral (p := p) (Δ := Δ) (u := complement A.scale A.op) A.nonzero hid).2

theorem nonCM_tate_rank :
    Module.finrank ℚ_[p] (LinearMap.ker (projector Δ p A.scale A.op)) =
      2 * Module.finrank ℂ (nonCMSubspace Δ) := by
  let : Module.Finite ℤ_[p] (TateModule p (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let : Module.Free ℤ_[p] (TateModule p (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  rw [nonCM_tate_image, extendedAction_apply, rank_baseChange]
  exact (image_rank p _ A.nonzero A.other_identity).symm.trans (A.other_rank p)

theorem dimension_sum (Δ : Subgroup (ZMod N)ˣ) :
    Module.finrank ℂ (cmSubspaceDelta N Δ) + Module.finrank ℂ (nonCMSubspace Δ) =
      Analytic.genus (gammaDelta N Δ) := by
  obtain ⟨B⟩ := exists_cm_operator Δ
  let : Module.Finite ℤ_[2] (TateModule 2 (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N 2 Δ).1
  have hr := (projector Δ 2 B.scale B.op).finrank_range_add_finrank_ker
  rw [(B.rational_projector 2).2.2, nonCM_tate_rank B 2,
    finrank_arithmeticJacobianTate_eq_twice_analyticGenus] at hr
  omega

variable {I : PicModel ↥(xHFunctionFieldBar N Δ)}
  (C : Factor I.fourier A.op) (D : Factor I.fourier (complement A.scale A.op))

theorem geometric_dimension_sum (c d : ℕ) [SmoothOfRelativeDimension c C.b]
    [SmoothOfRelativeDimension d D.b] : c + d = Analytic.genus (gammaDelta N Δ) := by
  have hc := geometric_dimension Δ C.law (C.realization A.image_eq) C.comm C.abelian c
  have hd := rank_of_points D.law D.comm D.abelian d D.points D.points_add 2
  have hd' := by
    let : SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) D.b :=
      D.other_dimension (A := A)
    exact rank_of_points D.law D.comm D.abelian (Module.finrank ℂ (nonCMSubspace Δ))
      D.points D.points_add 2
  have h := dimension_sum Δ
  omega

theorem geometric_cm_iff_large_nonCM (c d : ℕ) [SmoothOfRelativeDimension c C.b]
    [SmoothOfRelativeDimension d D.b] :
    2 * c < Analytic.genus (gammaDelta N Δ) - 1 ↔
      Analytic.genus (gammaDelta N Δ) + 1 < 2 * d := by
  have h := geometric_dimension_sum A C D c d
  omega

#print axioms complementary_projector
#print axioms nonCM_tate_image
#print axioms nonCM_tate_rank
#print axioms dimension_sum
#print axioms geometric_dimension_sum
#print axioms geometric_cm_iff_large_nonCM

end
end Paper60.Fixed
