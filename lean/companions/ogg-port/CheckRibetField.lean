import CheckRibetSign
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant

/-! # The quadratic CM subgroup as the absolute Galois group of the CM field

For every embedding of the given quadratic field into the algebraic closure,
the CM sign kernel fixes its image pointwise. The resulting equivalence of
Krull topological groups leaves the action on algebraic numbers unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Ribet

open NumberField TauCeti
open scoped Topology

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable {K : Type} [Field K] [NumberField K]
    [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    {D : ℕ} (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)

include hK hD in
/-- The kernel fixes exactly the image of the specified quadratic field. -/
theorem mem_cmSign_ker_iff_fixes (s : ℚbar ≃ₐ[ℚ] ℚbar) :
    s ∈ (cmSign hd κ).ker ↔ ∀ x : K, s (algebraMap K ℚbar x) = algebraMap K ℚbar x := by
  obtain ⟨a⟩ := Multiquadratic.nonempty_algEquiv_quadraticAlgebra_discr hK
  let z := a.symm QuadraticAlgebra.omega
  have hz : z ^ 2 = (Int.cast (-(D : ℤ)) : K) := by
    rw [show z = a.symm QuadraticAlgebra.omega from rfl, ← map_pow, pow_two,
      QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_zero, zero_mul, add_zero, map_intCast, hD]
  have hz' : (algebraMap K ℚbar z) ^ 2 = (Int.cast (-(D : ℤ)) : ℚbar) := by
    rw [← map_pow, hz, map_intCast]
  rw [mem_cmSign_ker_iff hd κ hz']
  refine ⟨fun hs x => ?_, fun h => h z⟩
  let j := IsScalarTower.toAlgHom ℚ K ℚbar
  have he : (s.toAlgHom.comp j).comp a.symm.toAlgHom = j.comp a.symm.toAlgHom :=
    QuadraticAlgebra.algHom_ext hs
  obtain ⟨y, rfl⟩ := a.symm.surjective x
  exact DFunLike.congr_fun he y

private def cmGalMulEquiv :
    (cmSign hd κ).ker ≃* (ℚbar ≃ₐ[K] ℚbar) where
  toFun s := AlgEquiv.ofRingEquiv (f := s.val.toRingEquiv)
    ((mem_cmSign_ker_iff_fixes hK hD hd κ s.val).mp s.property)
  invFun t := ⟨t.restrictScalars ℚ, (mem_cmSign_ker_iff_fixes hK hD hd κ _).mpr t.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem cmGalMulEquiv_continuous :
    Continuous (cmGalMulEquiv hK hD hd κ) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  have : FiniteDimensional K (E.restrictScalars ℚ) := hE
  have hfin : FiniteDimensional ℚ (E.restrictScalars ℚ) :=
    Module.Finite.trans K (E.restrictScalars ℚ)
  have ht : ((E.restrictScalars ℚ).fixingSubgroup : Set (ℚbar ≃ₐ[ℚ] ℚbar)) ∈ 𝓝 1 :=
    (krullTopology_mem_nhds_one_iff _ _ _).mpr ⟨_, hfin, Set.Subset.rfl⟩
  refine Filter.mem_map.mpr ?_
  filter_upwards [continuousAt_subtypeVal.preimage_mem_nhds
    (x := (1 : (cmSign hd κ).ker)) ht] with σ hσ
  exact hEs ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    ((IntermediateField.mem_fixingSubgroup_iff (E.restrictScalars ℚ) σ.val).mp hσ))

/-- The sign kernel and Gal(ℚbar/K) agree as topological groups. -/
def cmGalEquiv : (cmSign hd κ).ker ≃ₜ* (ℚbar ≃ₐ[K] ℚbar) := by
  let e := cmGalMulEquiv hK hD hd κ
  have hc : Continuous e.toEquiv := cmGalMulEquiv_continuous hK hD hd κ
  have hclosed : IsClosed ((cmSign hd κ).ker : Set (ℚbar ≃ₐ[ℚ] ℚbar)) :=
    isClosed_eq (cmSign_continuous hd κ) continuous_const
  have : CompactSpace (cmSign hd κ).ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  have : IsGalois K ℚbar := IsGalois.tower_top_of_isGalois ℚ K ℚbar
  exact ⟨e, hc, hc.homeoOfEquivCompactToT2.symm.continuous⟩

@[simp]
theorem cmGalEquiv_apply (s : (cmSign hd κ).ker) (z : ℚbar) :
    cmGalEquiv hK hD hd κ s z = s.val z := rfl

@[simp]
theorem cmGalEquiv_symm_apply (t : ℚbar ≃ₐ[K] ℚbar) (z : ℚbar) :
    ((cmGalEquiv hK hD hd κ).symm t).val z = t z := rfl

#print axioms mem_cmSign_ker_iff_fixes
#print axioms cmGalEquiv
#print axioms cmGalEquiv_apply
#print axioms cmGalEquiv_symm_apply

end
end Paper60.OggPort.Ribet
