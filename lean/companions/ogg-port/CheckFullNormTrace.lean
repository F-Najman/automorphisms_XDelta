import CheckCorollary34
import CheckNewformMultiplicity
import CheckDiamondHeckeCompare

/-! # The full Hecke norm trace in §4

The integral period comparison identifies the arithmetic trace with the
trace on two copies of the cusp space. Transposition reverses the word
T D T, which leaves it unchanged. No Galois irreducibility or omitted
prime hypothesis is needed.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open IndependentWork.HeckeInclusion
open scoped TensorProduct Matrix

noncomputable section

private theorem trace_integer_matrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (e : V ≃ₗ[K] (Fin n → K)) (A : Matrix (Fin n) (Fin n) ℤ) (F : Module.End K V)
    (h : ∀ x, e (F x) = (A.map (Int.castRingHom K)).mulVec (e x)) :
    LinearMap.trace K V F = (A.trace : K) := by
  have he : e.conj F = Matrix.toLin' (A.map (Int.castRingHom K)) := by
    refine LinearMap.ext fun x => ?_
    change e (F (e.symm x)) = (A.map (Int.castRingHom K)).mulVec x
    rw [h, e.apply_symm_apply]
  rw [← LinearMap.trace_conj' F e, he, Matrix.trace_toLin'_eq,
    ← AddMonoidHom.map_trace]
  rfl

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "C" => CuspForm (CohCarrier.GammaH N Δ) 2
local notation "Aop" => intermediateGoodTateOperator N Δ ∅ p k
local notation "Cop" => cuspHeckeGenerator N Δ ∅

theorem goodOperator_trace_triple (τ : k →+* ℂ) (i j : GoodHeckeGen N ∅) :
    τ (LinearMap.trace k W (Aop i * (Aop j * Aop i))) =
      2 * LinearMap.trace ℂ C (Cop j * Cop i * Cop i) := by
  obtain ⟨n, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices N Δ ∅ p k
  let : FiniteDimensional ℂ C := finiteDimensional_intermediateCuspForms N Δ
  let F := Cop i * (Cop j * Cop i)
  let M := A i * (A j * A i)
  have hc : LinearMap.trace ℂ (C × C) (LinearMap.prodMap F F) = (M.trace : ℂ) := by
    apply trace_integer_matrix eC
    intro x
    let P (a : GoodHeckeGen N ∅) := LinearMap.prodMap (Cop a) (Cop a)
    change eC (P i (P j (P i x))) = _
    simp only [P, hC, Matrix.mulVec_mulVec, M, Matrix.map_mul]
  have ht : LinearMap.trace k W (Aop i * (Aop j * Aop i)) = (Mᵀ.trace : k) := by
    apply trace_integer_matrix eT
    intro x
    simp only [mul_apply_eq_comp, hT, Matrix.mulVec_mulVec, M, Matrix.transpose_mul,
      Matrix.map_mul, mul_assoc]
  rw [ht, Matrix.trace_transpose, map_intCast, ← hc, LinearMap.trace_prodMap', ← two_mul]
  rw [show F = Cop i * (Cop j * Cop i) from rfl, LinearMap.trace_mul_comm]

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (τ : k →+* ℂ)
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "B" => intermediateJacobianAutTate N Δ p k (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "S" => SH (gammaDelta N Δ)
local notation "h₁" => gamma1_le_gammaDelta N Δ
local notation "h₀" => gammaDelta_le_gamma0 N Δ
local notation "hℓ" => (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg

/-- The arithmetic trace of the norm is twice the classical trace on the
full weight-two space at the intermediate level. -/
theorem heckeNorm_trace_eq_sumSqOp :
    τ (LinearMap.trace k W (T * B)) =
      2 * LinearMap.trace ℂ S (sumSqOp h₁ h₀ ℓ hℓ) := by
  let i : GoodHeckeGen N ∅ := .inl ⟨ℓ, Fact.out, hg, Set.notMem_empty _⟩
  let j : GoodHeckeGen N ∅ := .inr (primeDiamond hg)⁻¹
  let e := DiamondCompare.identify N Δ
  have ht : e.conjRingEquiv (Cop i) = heckeH h₁ h₀ ℓ := by
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke N Δ Fact.out hg
  have hd : e.conjRingEquiv (Cop j) = diamondH h₁ h₀ (primeDiamond hg)⁻¹ :=
    DiamondCompare.compare_diamond N Δ _
  rw [act_diamond]
  change τ (LinearMap.trace k W (Aop i * (Aop j * Aop i))) = _
  rw [goodOperator_trace_triple, ← LinearMap.trace_conj' _ e]
  change 2 * LinearMap.trace ℂ S (e.conjRingEquiv (Cop j * Cop i * Cop i)) = _
  rw [map_mul e.conjRingEquiv, map_mul e.conjRingEquiv, hd, ht]
  rfl

#print axioms goodOperator_trace_triple
#print axioms heckeNorm_trace_eq_sumSqOp

end

end Paper60.OggPort
