import Paper60.X13ModelWork.DegreeAndGeneration.Result
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation

/-! A meromorphic coordinate with one pole has degree equal to its pole order. -/

namespace Paper60.IndependentWork.SinglePole

open TauCeti.RiemannSurface
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_X)
open scoped IntermediateField Manifold

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- A meromorphic function with its only pole of order `n` at `P` gives an extension of degree
`n` over the rational function field in that coordinate. -/
theorem finrank_of_single_pole {f : MeromorphicFunction X} {P : X} {n : ℕ} (hn : 0 < n)
    (horder : MeromorphicFunction.order P f = (-(n : ℤ) : WithTop ℤ))
    (hreg : ∀ Q ≠ P, 0 ≤ MeromorphicFunction.order Q f) :
    Module.finrank ℂ⟮f⟯ (MeromorphicFunction X) = n := by
  let F := MeromorphicFunction X
  have hp : f P = OnePoint.infty := by
    by_contra h
    have hnonneg := MeromorphicFunction.order_nonneg_iff.mpr h
    rw [horder] at hnonneg
    have hz : (0 : ℤ) ≤ -(n : ℤ) := WithTop.coe_le_coe.mp hnonneg
    omega
  have hnc : f ∉ Set.range (algebraMap ℂ F) := by
    rintro ⟨c, rfl⟩
    change (algebraMap ℂ (MeromorphicFunction X) c) P = OnePoint.infty at hp
    rw [MeromorphicFunction.coe_algebraMap] at hp
    exact OnePoint.coe_ne_infty c hp
  have ht := X13ModelWork.SexticExtension.transcendental_of_notMem_range hnc
  have hne := MeromorphicFunction.exists_apply_ne_of_notMem_range_algebraMap hnc
  let β : FiniteHolomorphicMap X (OnePoint ℂ) := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hne
  have hm : localMultiplicity β P = n := by
    have h := (MeromorphicFunction.order_eq_neg_localMultiplicity hne hp).symm.trans horder
    have hz : -(localMultiplicity (⇑f) P : ℤ) = -(n : ℤ) := WithTop.coe_injective h
    change localMultiplicity (⇑f) P = n
    omega
  have hβ : degree β = n := by
    classical
    rw [degree_eq_fiber_sum β OnePoint.infty]
    have hfs : (β.finite_fiber OnePoint.infty).toFinset = {P} := by
      ext Q
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_singleton]
      change f Q = OnePoint.infty ↔ Q = P
      exact ⟨fun h ↦ not_ne_iff.mp (fun hne' ↦
        (MeromorphicFunction.order_nonneg_iff.mp (hreg Q hne')) h),
        fun h ↦ h.symm ▸ hp⟩
    rw [hfs, Finset.sum_singleton, hm]
  let e := RatFunc.algEquivOfTranscendental f ht
  let φ : RatFunc ℂ →ₐ[ℂ] F :=
    (MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom
  have hφ : φ = ratFuncEmb f ht := by
    refine X13ModelWork.DegreeAndGeneration.ratFunc_algHom_ext ?_
    rw [ratFuncEmb_X]
    apply MeromorphicFunction.ext
    intro Q
    simp [φ, MeromorphicFunction.ratFuncEquiv_X, β]
  let _ : Algebra (RatFunc ℂ) (MeromorphicFunction X) := φ.toRingHom.toAlgebra
  let _ : Algebra (RatFunc ℂ) ℂ⟮f⟯ := e.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc ℂ) ℂ⟮f⟯ F :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      congrArg (fun χ : RatFunc ℂ →ₐ[ℂ] F ↦ χ r) hφ
  have he : Module.finrank (RatFunc ℂ) ℂ⟮f⟯ = 1 :=
    Module.finrank_of_bijective_algebraMap e.bijective
  have hdeg : Module.finrank (RatFunc ℂ) F = degree β := by
    refine MeromorphicFunction.finrank_ratFunc_eq_degree (X := X) β ?_
    rfl
  rw [← Module.finrank_mul_finrank (RatFunc ℂ) ℂ⟮f⟯ F, he, one_mul] at hdeg
  exact hdeg.trans hβ

end

end Paper60.IndependentWork.SinglePole
