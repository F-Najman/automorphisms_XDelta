import CheckNativeDifferentialGenus
import CheckArithmeticNonCMFaithfulness
import CheckFourierGenus

set_option autoImplicit false

/-! Exact Tate ranks from the native complex period lattice and the arithmetic
Fourier coefficient extension. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped Manifold TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

section Complex

variable {F : Type} [Field F] [Algebra ℂ F] (p : ℕ) [Fact p.Prime]

/-- The native complex Picard Tate module is free over `ℤ_[p]`, of rank
twice the genus computed by Tau Ceti. -/
theorem complexNativeTate_free_and_finrank_eq_twice_genus (hfg : TauCeti.IsFunctionField ℂ F) :
    Module.Free ℤ_[p] (TateModule p (Pic0 ℂ F)) ∧
      Module.finrank ℤ_[p] (TateModule p (Pic0 ℂ F)) = 2 * TauCeti.genus ℂ F := by
  have : IsCurveOver ℂ F := by
    obtain ⟨f, hf, hfin⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental f hf
  have : Algebra.EssFiniteType ℂ F := hfg.essFiniteType
  have : HasCanonicalDivisor (K := ℂ) (F := F) := hasCanonicalDivisor_of_isCurveOver
  obtain ⟨top, chart, hman, hcomp, ht2, hconn, hF⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex F hfg
  let : TopologicalSpace (Place ℂ F) := top
  let : ChartedSpace ℂ (Place ℂ F) := chart
  let := hman
  let := hcomp
  let := ht2
  let := hconn
  obtain ⟨L, hfree, hfinite, hLrank, ⟨J⟩⟩ :=
    Pic0.exists_addEquiv_quotient_submodule_of_chartedSpace_complex F hfg hF
  let := hfree
  let := hfinite
  let B := Module.Free.chooseBasis ℤ L
  let : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  classical
  let e := (PeriodTate.tateEquivOfInjective (p := p) J.toAddMonoidHom J.injective
    (fun y _ => J.surjective y)).trans (PeriodTate.phi2 ℂ p L B).symm
  have : Module.Free ℤ_[p] (ℤ_[p] ⊗[ℤ] L) := Module.Free.of_basis (Algebra.TensorProduct.basis ℤ_[p] B)
  refine ⟨Module.Free.of_equiv e.symm, ?_⟩
  calc
    Module.finrank ℤ_[p] (TateModule p (Pic0 ℂ F)) = Module.finrank ℤ_[p] (ℤ_[p] ⊗[ℤ] L) := e.finrank_eq
    _ = Module.finrank ℤ L := Module.finrank_baseChange
    _ = 2 * AlgebraicCurve.genus ℂ F := hLrank
    _ = 2 * TauCeti.genus ℂ F := by rw [native_genus_eq_tauCeti_genus hfg]

end Complex

section Arithmetic

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime]

local notation "Fa" => ModularCurve.laurentBaseChange ℂ (xHFunctionField N Δ)

/-- The arithmetic intermediate Jacobian Tate module is free of rank twice
the genus of the compact intermediate modular curve. -/
theorem arithmeticJacobianTate_free_and_finrank_eq_twice_analyticGenus :
    Module.Free ℤ_[p] (TateModule p (JH N Δ)) ∧
      Module.finrank ℤ_[p] (TateModule p (JH N Δ)) = 2 * Analytic.genus (gammaDelta N Δ) := by
  have hfg : TauCeti.IsFunctionField ℂ Fa := (intermediateFourierFieldGenerators N Δ).2
  obtain ⟨hfree, hdim⟩ := complexNativeTate_free_and_finrank_eq_twice_genus p hfg
  have := hfree
  let ι : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := arithmeticNativeTateEquiv N Δ p ι
  refine ⟨Module.Free.of_equiv e.symm, ?_⟩
  calc
    _ = Module.finrank ℤ_[p] (TateModule p (Pic0 ℂ Fa)) := e.finrank_eq
    _ = 2 * TauCeti.genus ℂ Fa := hdim
    _ = 2 * Analytic.genus (gammaDelta N Δ) := by rw [genus_complexFourierField_eq_analyticGenus]

/-- Over any field of Tate coefficients, the actual arithmetic intermediate
Jacobian has Tate dimension twice the analytic genus. -/
theorem finrank_arithmeticJacobianTate_eq_twice_analyticGenus
    (k : Type) [Field k] [Algebra ℤ_[p] k] :
    Module.finrank k (k ⊗[ℤ_[p]] TateModule p (JH N Δ)) =
      2 * Analytic.genus (gammaDelta N Δ) := by
  obtain ⟨hfree, hdim⟩ := arithmeticJacobianTate_free_and_finrank_eq_twice_analyticGenus N Δ p
  have := hfree
  exact Module.finrank_baseChange.trans hdim

end Arithmetic

#print axioms complexNativeTate_free_and_finrank_eq_twice_genus
#print axioms arithmeticJacobianTate_free_and_finrank_eq_twice_analyticGenus
#print axioms finrank_arithmeticJacobianTate_eq_twice_analyticGenus

end
end Paper60.OggPort
