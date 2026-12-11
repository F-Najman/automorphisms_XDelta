import Paper60.IndependentWork.X13BranchStabilizer.Result
import TauCeti.FieldTheory.RatFunc.Mobius

/-! Projective and rational-function descriptions of the same Möbius map. -/

namespace Paper60.ProjectiveMobius

open Polynomial
open Paper60.IndependentWork.X13BranchStabilizer (det_ne_zero')
open scoped MatrixGroups

theorem lin_ne_zero {K : Type*} [Field K] {c d : K} (h : c ≠ 0 ∨ d ≠ 0) :
    (C c * X + C d : K[X]) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : K[X] => p.coeff 1) h0
  have h2 := congrArg (fun p : K[X] => p.coeff 0) h0
  simp at h1 h2
  tauto

variable {K : Type*} [Field K] [DecidableEq K]

theorem row_ne_zero (g : GL (Fin 2) K) : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_or, not_not] at h
  apply det_ne_zero' g
  simp [h.1, h.2]

/-- Two invertible matrices inducing the same map of `ℙ¹(K)` give the same linear fractional
transformation of `K(X)`. -/
theorem mobiusOf_eq_of_smul_eq [Infinite K] (g g' : GL (Fin 2) K)
    (h : ∀ p : OnePoint K, g • p = g' • p) :
    RatFunc.mobiusOf (g 0 0) (g 0 1) (g 1 0) (g 1 1) =
      RatFunc.mobiusOf (g' 0 0) (g' 0 1) (g' 1 0) (g' 1 1) := by
  set P : K[X] := (C (g 0 0) * X + C (g 0 1)) * (C (g' 1 0) * X + C (g' 1 1)) -
    (C (g' 0 0) * X + C (g' 0 1)) * (C (g 1 0) * X + C (g 1 1)) with hPdef
  set Q : K[X] := (C (g 1 0) * X + C (g 1 1)) * (C (g' 1 0) * X + C (g' 1 1)) with hQdef
  have hQ : Q ≠ 0 := mul_ne_zero (lin_ne_zero (row_ne_zero g)) (lin_ne_zero (row_ne_zero g'))
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Polynomial.finite_setOfPred_isRoot hQ).infinite_compl
    intro ρ hρ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsRoot, hQdef, eval_mul, eval_add, eval_C,
      eval_X, mul_eq_zero, not_or] at hρ
    have hp := h ρ
    rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite] at hp
    simp only [hρ.1, hρ.2, ↓reduceIte, OnePoint.coe_eq_coe] at hp
    rw [div_eq_div_iff hρ.1 hρ.2] at hp
    simp only [Set.mem_ofPred_eq, IsRoot, hPdef, eval_sub, eval_mul, eval_add, eval_C, eval_X]
    linear_combination hp
  rw [RatFunc.mobiusOf_def, RatFunc.mobiusOf_def,
    div_eq_div_iff (RatFunc.mobiusOf_den_ne_zero (det_ne_zero' g))
      (RatFunc.mobiusOf_den_ne_zero (det_ne_zero' g'))]
  have := congrArg (algebraMap K[X] (RatFunc K)) hP
  simp only [hPdef, map_sub, map_mul, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    map_zero] at this
  linear_combination this

end Paper60.ProjectiveMobius
