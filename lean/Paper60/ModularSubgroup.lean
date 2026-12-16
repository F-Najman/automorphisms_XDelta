import TauCeti.Geometry.Diffeomorphism.Group
import Paper60.ModularAutomorphisms

namespace Paper60.Analytic
open scoped MatrixGroups UpperHalfPlane

/-- Biholomorphisms induced by the projective real normalizer of the modular group. -/
def modularAutSubgroup (H : Subgroup SL(2, ℤ)) : Subgroup (Aut H) where
  carrier := {u | IsModular u}
  one_mem' := by
    refine (modular_iff_on_upperHalfPlane _).mpr ⟨1, fun z ↦ ?_⟩
    simp
  mul_mem' {u v} hu hv := by
    obtain ⟨g, hg⟩ := (modular_iff_on_upperHalfPlane u).mp hu
    obtain ⟨h, hh⟩ := (modular_iff_on_upperHalfPlane v).mp hv
    refine (modular_iff_on_upperHalfPlane _).mpr ⟨g * h, fun z ↦ ?_⟩
    change u (v _) = _
    rw [hh, hg, Subgroup.coe_mul, mul_smul]
  inv_mem' {u} hu := by
    obtain ⟨g, hg⟩ := (modular_iff_on_upperHalfPlane u).mp hu
    refine (modular_iff_on_upperHalfPlane _).mpr ⟨g⁻¹, fun z ↦ ?_⟩
    apply u.injective
    change u (u.symm _) = u _
    rw [u.apply_symm_apply, hg, Subgroup.coe_inv, smul_inv_smul]

@[simp] theorem mem_modularAutSubgroup {H : Subgroup SL(2, ℤ)} {u : Aut H} :
    u ∈ modularAutSubgroup H ↔ IsModular u := Iff.rfl

end Paper60.Analytic
