import TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! # The Cauchy kernel under a change of coordinate

Factor the difference of two evaluations by the diagonal equation.
The remaining unit has a jointly analytic logarithmic derivative, so the
singular part is independent of the local coordinate.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Paper60.OggPort.Cauchy
open Function Filter
open scoped Topology
noncomputable section

/-- Two-point divided difference of a holomorphic function. -/
theorem exists_analyticAt_dividedDifference {g : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticAt ℂ g a) :
    ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (a,a) ∧
      ∀ᶠ p in 𝓝 (a,a), g p.1 - g p.2 = (p.1 - p.2) * U p := by
  let T := fun (p : ℂ × ℂ) (i : Bool) => if i then p.1 - p.2 else p.2
  let x := T (a,a)
  have ht : AnalyticAt ℂ T (a,a) := by
    refine analyticAt_pi_iff.2 ?_
    rintro (_|_)
    · exact analyticAt_snd
    · exact analyticAt_fst.sub analyticAt_snd
  have he (i : Bool) : AnalyticAt ℂ (fun z : Bool → ℂ => z i) x :=
    analyticAt_pi_iff.1 analyticAt_id i
  have hf : AnalyticAt ℂ (fun z : Bool → ℂ => g (z true + z false)) x :=
    hg.comp_of_eq ((he true).add (he false)) (by simp [x,T])
  obtain ⟨U,hU,hgU⟩ := hf.exists_sub_update_eventuallyEq_coord_sub_smul true
  refine ⟨U ∘ T, hU.comp ht, ?_⟩
  filter_upwards [ht.continuousAt.eventually hgU] with p hp
  simpa [x,T, comp_apply, smul_eq_mul] using hp

private theorem kernel_factor_deriv {g : ℂ → ℂ} {U : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hg : AnalyticAt ℂ g p.1) (hU : AnalyticAt ℂ U p)
    (he : ∀ᶠ q in 𝓝 p, g q.1 - g q.2 = (q.1 - q.2) * U q) :
    deriv g p.1 = U p + (p.1 - p.2) * fderiv ℂ U p (1,0) := by
  have ht : Tendsto (fun z => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh : HasDerivAt (fun z => U (z,p.2)) (fderiv ℂ U p (1,0)) p.1 :=
    hU.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,p.2)) p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _))
  have hl := hg.differentiableAt.hasDerivAt.sub_const (g p.2)
  have hr := ((hasDerivAt_id' p.1).sub_const p.2).mul hh
  have eq : (fun z => g z - g p.2) =ᶠ[𝓝 p.1] fun z => (z-p.2) * U (z,p.2) :=
    ht.eventually he
  simpa only [one_mul] using hl.unique (hr.congr_of_eventuallyEq eq)

theorem exists_analyticAt_kernel_sub_inv {g : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticAt ℂ g a) (hg' : deriv g a ≠ 0) :
    ∃ K : ℂ × ℂ → ℂ, AnalyticAt ℂ K (a,a) ∧ ∀ᶠ p in 𝓝 (a,a), p.1 ≠ p.2 →
      deriv g p.1 / (g p.1 - g p.2) - (p.1 - p.2)⁻¹ = K p := by
  obtain ⟨U,hU,he⟩ := exists_analyticAt_dividedDifference hg
  have hu : U (a,a) ≠ 0 := by
    have hh := kernel_factor_deriv (p := (a,a)) hg hU he
    simpa [hh] using hg'
  let L := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)
  have hd : AnalyticAt ℂ (fun p => fderiv ℂ U p (1,0)) (a,a) :=
    (L.analyticAt _).comp_of_eq hU.fderiv rfl
  refine ⟨fun p => fderiv ℂ U p (1,0) / U p, hd.div hU hu, ?_⟩
  filter_upwards [he.eventually_nhds,hU.eventually_analyticAt,
    hU.continuousAt.eventually_ne hu,
    (continuousAt_fst (p := (a,a))).eventually hg.eventually_analyticAt] with p hp h₁ h₂ h₃
  intro hne
  rw [hp.self_of_nhds, kernel_factor_deriv h₃ h₁ hp]
  have h₄ := sub_ne_zero.mpr hne
  field_simp
  ring

/-- The change of coordinate contributes a holomorphic kernel on a
neighbourhood of the diagonal, including the diagonal itself. -/
theorem exists_analyticAt_kernel_sub {g h : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticAt ℂ g a) (hh : AnalyticAt ℂ h a)
    (hg' : deriv g a ≠ 0) (hh' : deriv h a ≠ 0) :
    ∃ K : ℂ × ℂ → ℂ, AnalyticAt ℂ K (a,a) ∧ ∀ᶠ p in 𝓝 (a,a), p.1 ≠ p.2 →
      deriv g p.1 / (g p.1 - g p.2) - deriv h p.1 / (h p.1 - h p.2) = K p := by
  obtain ⟨U,hU,hu⟩ := exists_analyticAt_kernel_sub_inv hg hg'
  obtain ⟨V,hV,hv⟩ := exists_analyticAt_kernel_sub_inv hh hh'
  refine ⟨U - V, hU.sub hV, ?_⟩
  filter_upwards [hu,hv] with p hp hq
  intro hne
  rw [Pi.sub_apply, ← hp hne, ← hq hne, sub_sub_sub_cancel_right]

#print axioms exists_analyticAt_dividedDifference
#print axioms exists_analyticAt_kernel_sub_inv
#print axioms exists_analyticAt_kernel_sub
end
end Paper60.OggPort.Cauchy
