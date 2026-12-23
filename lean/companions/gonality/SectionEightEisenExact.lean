import CheckScanTrivialNew
import SectionEightEisenTrace

/-! # Dimension and exact Hecke traces when the test forms give a basis -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen
open AlgebraicCurve ModularCurve Paper60.OggHecke
open SectionSeven CMBridgeWork.DimensionBridge IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2 Paper60.Hecke
open scoped Classical TensorProduct
noncomputable section

theorem dimension (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    Module.finrank ℂ (Eta.Space Δ) = Analytic.genus (gammaDelta N Δ) := by
  let p := 2
  let : Fact p.Prime := ⟨Nat.prime_two⟩
  let C := CuspForm (CohCarrier.GammaH N Δ) 2
  obtain ⟨n, _, eC, eT, _, _⟩ := exists_integral_goodOperator_matrices N Δ ∅ p (PadicAlgCl p)
  have hc := eC.finrank_eq
  have ht := eT.finrank_eq
  have hfin : Module.Finite ℂ C := Module.Finite.equiv (DiamondCompare.identify N Δ).symm
  rw [Module.finrank_prod, Module.finrank_pi, (DiamondCompare.identify N Δ).finrank_eq] at hc
  rw [finrank_arithmeticJacobianTate_eq_twice_analyticGenus, Module.finrank_pi] at ht
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [two_mul]; exact hc.trans ht.symm)

open Eta

/-- On a basis the inverse diamond and Hecke matrices give the entire trace. -/
theorem matrix_trace_exact {N p : ℕ} [NeZero N] [NeZero p] {H : Subgroup (ZMod N)ˣ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (hg : p.Coprime N)
    (forms : ι → Space H) (hli : LinearIndependent ℂ forms)
    (hd : Fintype.card ι = Module.finrank ℂ (Space H))
    (D A : Matrix ι ι ℤ)
    (hA : ∀ i, hecke H p (forms i) = ∑ j : ι, (A j i : ℂ) • forms j)
    (hD : ∀ i, diamond H (ZMod.unitOfCoprime p hg)⁻¹ (forms i) = ∑ j : ι, (D j i : ℂ) • forms j) :
    (LinearMap.trace ℂ (Space H) (sumSqOp (gamma1_le_gammaDelta N H)
        (gammaDelta_le_gamma0 N H) p hg)).re = ((D * A * A).trace : ℝ) := by
  let : FiniteDimensional ℂ (Space H) := finiteDimensional_SH
  let b := basisOfLinearIndependentOfCardEqFinrank' forms hli hd
  have hb : ⇑b = forms := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  let X : Matrix ι ι ℂ := fun i j => D i j
  let Y : Matrix ι ι ℂ := fun i j => A i j
  have ht : hecke H p = Matrix.toLin b b Y := by
    apply b.ext
    intro i
    rw [Matrix.toLin_self, hb]
    exact hA i
  have hu : diamond H (ZMod.unitOfCoprime p hg)⁻¹ = Matrix.toLin b b X := by
    apply b.ext
    intro i
    rw [Matrix.toLin_self, hb]
    exact hD i
  change (LinearMap.trace ℂ (Space H)
    (diamond H (ZMod.unitOfCoprime p hg)⁻¹ * hecke H p * hecke H p)).re = _
  rw [ht, hu, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← Matrix.toLin_mul, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
  have hcast : (X * Y * Y).trace = (((D * A * A).trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Y]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

#print axioms dimension
#print axioms matrix_trace_exact
end
end Paper60.OggPort.Scan.Eisen
