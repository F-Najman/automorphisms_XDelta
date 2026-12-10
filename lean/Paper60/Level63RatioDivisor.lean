import Paper60.Level63CanonicalFieldGeneration
import Paper60.Level63CuspPoleDivisor
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place

/-! # The common pole divisor of the level-63 ratios on algebraic places -/

namespace Paper60.Level63
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped BigOperators

noncomputable section

private abbrev X := Analytic.Curve (gammaDelta 63 delta63)
private abbrev L := MeromorphicFunction X

local instance : CompactSpace X :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Twice the sum of the eight possible pole places of the eta ratios. -/
def etaPolePlaceDivisor : Divisor ℂ L :=
  (2 : ℤ) • ∑ P ∈ etaPolePoints.map MeromorphicFunction.placeEquiv.toEmbedding,
    WeilDivisor.ofPoint P

/-- The order bounds at points and at places involve the same coefficient. -/
@[simp] theorem etaPolePlaceDivisor_coeff (x : X) :
    etaPolePlaceDivisor.coeff (MeromorphicFunction.place x) = etaPoleDivisor.coeff x := by
  classical
  have hm : MeromorphicFunction.place x ∈ etaPolePoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ etaPolePoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [etaPolePlaceDivisor, etaPoleDivisor, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint, hm]

theorem etaPolePlaceDivisor_effective : 0 ≤ etaPolePlaceDivisor := by
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  exact (etaPolePlaceDivisor_coeff x) ▸ WeilDivisor.coeff_nonneg etaPoleDivisor_effective x

theorem etaPolePlaceDivisor_degree : Divisor.degree etaPolePlaceDivisor = 16 := by
  classical
  simp [etaPolePlaceDivisor, map_sum, Finset.sum_map, etaPolePoints_card]

theorem etaCuspRatio_mem_riemannRochSpace (f : CuspForm etaLevel63 2) :
    etaCuspRatio f ∈ riemannRochSpace etaPolePlaceDivisor := by
  by_cases hf : etaCuspRatio f = 0
  · rw [hf]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hf).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change -etaPolePlaceDivisor.coeff (MeromorphicFunction.place x) ≤
    (MeromorphicFunction.place x).ord (etaCuspRatio f)
  rw [etaPolePlaceDivisor_coeff, ← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hf]
  exact etaCuspRatio_order_ge_neg_divisor f x

/-- Eighteen independent quadratic products suffice for any family of level-63 eta ratios
to generate the meromorphic function field of the compact modular curve. -/
theorem adjoin_etaCuspRatio_eq_top_of_products {ι : Type*} (f : ι → CuspForm etaLevel63 2)
    (p : Fin 18 → ι × ι)
    (hp : LinearIndependent ℂ (fun j ↦ etaCuspRatio (f (p j).1) * etaCuspRatio (f (p j).2))) :
    IntermediateField.adjoin ℂ (Set.range fun i ↦ etaCuspRatio (f i)) = ⊤ :=
  adjoin_eq_top_of_eighteen_independent_products MeromorphicFunction.isFunctionField _
    etaPolePlaceDivisor_effective etaPolePlaceDivisor_degree.le
    (fun i ↦ etaCuspRatio_mem_riemannRochSpace (f i)) p hp

end
end Paper60.Level63
