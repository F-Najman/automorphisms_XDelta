import Paper60.IndependentWork.GeneralizedEta
import Paper60.Yang37FibreLabels

/-! The generalized eta units for two independent relations at level 37. -/

namespace Paper60.Yang37

open CongruenceSubgroup UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.ModularForm TauCeti.RiemannSurface
open Paper60.IndependentWork.X13Hyperelliptic Paper60.IndependentWork.GeneralizedEta
open Paper60.X13ModelWork.CompactDescent
open scoped Manifold MatrixGroups

set_option autoImplicit false

/-- The first unit gives the exponent bound. The second expresses the class of
the orbit of 4 minus that of 1 as five times the corresponding class for 2. -/
inductive UnitType
  | bound
  | relation

def unitExponents : UnitType → V
  | .bound => exponents false
  | .relation => fun j => (if orbit 1 (g j) then 1 else 0) - (if orbit 2 (g j) then 1 else 0)

variable (t : UnitType)

noncomputable def etaUnit : ℍ → ℂ :=
  etaProd 37 Finset.univ g (unitExponents t)

theorem etaUnit_invariant :
    ∀ γ ∈ gammaDelta 37 (NormalizerLean.pmOne 37), ∀ τ : ℍ, etaUnit t (γ • τ) = etaUnit t τ := by
  intro γ hγ τ
  have invariant {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma1 37) :
      etaUnit t (δ • τ) = etaUnit t τ :=
    etaProd_smul_of_mem_Gamma1 37 Finset.univ g (unitExponents t)
      (by cases t <;> decide +kernel) (by cases t <;> decide +kernel) hδ τ
  obtain ⟨hc, u, hu, hd⟩ := mem_gammaDelta_entries_iff.mp hγ
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl
  · exact invariant (mem_Gamma1_iff.mpr ⟨Gamma0_mem.mpr hc, by simpa using hd.symm⟩)
  · have hneg : -γ ∈ Gamma1 37 := by
      refine mem_Gamma1_iff.mpr ⟨Gamma0_mem.mpr ?_, ?_⟩
      · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
      · simp [Matrix.SpecialLinearGroup.coe_neg, ← hd]
    simpa only [ModularGroup.SL_neg_smul] using invariant hneg

/-- Each generalized eta factor is nonvanishing in the upper half-plane. -/
theorem etaUnit_ne_zero (τ : ℍ) : etaUnit t τ ≠ 0 := by
  unfold etaUnit etaProd siegelProd
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ ?_
  refine siegelFunction_ne_zero (fun s hs ↦ ?_) (scale 37 τ).im_pos
  have h := congrFun hs (0 : Fin 2)
  change (g i : ℝ) / (37 : ℝ) = (s 0 : ℝ) at h
  have hg : g i = s 0 * 37 := by
    exact_mod_cast (div_eq_iff (by norm_num : (37 : ℝ) ≠ 0)).mp h
  have hi := i.isLt
  unfold g at hg
  omega

/-- The nonzero meromorphic extension of the eta product to compact X₁(37). -/
theorem etaUnit_exists :
    ∃ f : MeromorphicFunction (Analytic.Curve (gammaDelta 37 (NormalizerLean.pmOne 37))),
      f ≠ 0 ∧ ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (etaUnit t τ : OnePoint ℂ) := by
  have hd : MDiff (etaUnit t) := mdiff_etaProd 37 (unitExponents t)
  have hg : CuspGrowth (etaUnit t) := cuspGrowth_etaProd 37 (unitExponents t)
  let H := gammaDelta 37 (NormalizerLean.pmOne 37)
  let f := meromorphicOfInvariant H (etaUnit t) hd (etaUnit_invariant t) hg
  have hf (τ : ℍ) : f (ofQuotient (Quotient.mk _ τ)) = (etaUnit t τ : OnePoint ℂ) :=
    meromorphicOfInvariant_ofQuotient_mk H hd (etaUnit_invariant t) hg τ
  refine ⟨f, ?_, hf⟩
  intro h
  have hz := MeromorphicFunction.finitePart_of_eq_coe (hf UpperHalfPlane.I)
  rw [h, MeromorphicFunction.finitePart_zero, Pi.zero_apply] at hz
  exact etaUnit_ne_zero t _ hz.symm

end Paper60.Yang37
