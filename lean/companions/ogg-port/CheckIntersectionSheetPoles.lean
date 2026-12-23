import CheckIntersectionSheetGlue

/-! # The common base pole of the sheets

Every sheet contributes the same pullback of the fixed pole at o.
The ramification-weighted cardinality of a fibre therefore gives the
factor multiplying this pullback in the kernel expansion.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace Paper60.OggPort.Cauchy

open Function Set Filter TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology Classical

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [CompactSpace Y]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [CompactSpace Y] in
theorem fibrePoles_apply (B : FiniteHolomorphicMap Y X) (o : X) (z : Y) :
    fibrePoles B o z = if B z = o then (localMultiplicity B z : ℂ) else 0 := by
  simp [fibrePoles, Finsupp.single_apply]

open scoped ContDiff in
omit [T2Space X] [T2Space Y] [CompactSpace Y] in
theorem fibrePoles_aut_comp (b B : FiniteHolomorphicMap Y X)
    (v : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (o : X) (hB : (B : Y → X) = v ∘ b) :
    fibrePoles B o = fibrePoles b (v⁻¹ o) := by
  ext z
  have hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) v := v.mdifferentiable (by simp)
  have he : localMultiplicity v (b z) = 1 :=
    (localMultiplicity_eq_one_iff (.of_forall hv)).mpr
      ⟨Set.univ, Filter.univ_mem, v.injective.injOn⟩
  have hz : v (b z) = o ↔ b z = v⁻¹ o := v.toEquiv.eq_symm_apply.symm
  rw [fibrePoles_apply, fibrePoles_apply, hB, comp_apply, hz,
    localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall hv)
      (.of_forall b.holomorphic), he, one_mul]

variable [CompactSpace X] [ConnectedSpace X]

theorem HasKernelExpansion.of_sheet_poles {a b A B : FiniteHolomorphicMap Y X}
    {ω : OneForm Y} {R : Y →₀ ℂ} (o : X) (K : Y → ℂ → Y → ℂ) (r : Y → Y → ℂ)
    (hω : ∀ z, let c := chartAt ℂ z
      ω.coeff c =ᶠ[𝓝 (c z)] fun t => ((fiberMultiset a (A (c.symm t))).map (K z t)).sum)
    (hR : ∀ z, R z = ((fiberMultiset a (A z)).map (r z)).sum)
    (hs : ∀ z q, a q = A z → HasSheetExpansion a b A B z q (K z)
      (r z q - (if B z = o then (localMultiplicity B z : ℂ) else 0))) :
    HasKernelExpansion a b A B ω (R - (RiemannSurface.degree a : ℂ) • fibrePoles B o) := by
  apply HasKernelExpansion.of_sheets
  intro z
  refine ⟨K z, fun q => r z q - fibrePoles B o z,
    (hω z).filter_mono nhdsWithin_le_nhds, ?_, ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hR, Multiset.sum_map_sub,
      Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, a.card_fiberMultiset]
  · intro q hq
    rw [fibrePoles_apply]
    exact hs z q hq

#print axioms fibrePoles_apply
#print axioms fibrePoles_aut_comp
#print axioms HasKernelExpansion.of_sheet_poles

end
end Paper60.OggPort.Cauchy
