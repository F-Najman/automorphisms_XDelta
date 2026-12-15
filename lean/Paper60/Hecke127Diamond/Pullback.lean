import Paper60.Hecke127Diamond.Eigenspaces

/-! # The `+1` eigenspace of the diamond is the pullback of S₂(Γ₀(63))

Γ_Δ₆₃ has index two in Γ₀(63), and `diamondSL` represents the nontrivial coset. A cusp form
for Γ_Δ₆₃ is invariant under Γ₀(63) exactly when it is fixed by `D`. So the restriction map
from weight-two cusp forms on Γ₀(63) is an isomorphism onto `plusSpace`. In particular
S₂(Γ₀(63)) has dimension five.

This file does not compare Hecke operators on Γ₀(63) with `T`. -/

namespace Paper60.Level63.Hecke127Diamond

open HeckeAt127 CanonicalOrbit CanonicalQExpansion DeckCentral CongruenceSubgroup Matrix.SpecialLinearGroup
  UpperHalfPlane Module
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- Γ₀(63) in `GL(2, ℝ)`. -/
abbrev GroupZero : Subgroup (GL (Fin 2) ℝ) := (Gamma0 63).map (mapGL ℝ)

/-- Weight-two cusp forms on Γ₀(63). -/
abbrev S0 := CuspForm GroupZero 2

private theorem group63_le : Group63 ≤ GroupZero :=
  Subgroup.map_mono (gammaDelta_le_gamma0 63 delta63)

/-- Pullback of cusp forms from Γ₀(63) to Γ_Δ₆₃. -/
def pullback : S0 →ₗ[ℂ] S where
  toFun := CuspForm.restrict group63_le
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_pullback (f : S0) : (pullback f : ℍ → ℂ) = f := rfl

theorem pullback_injective : Function.Injective pullback :=
  CuspForm.restrict_injective group63_le

/-- Every element of Γ₀(63) lies in Γ_Δ₆₃ or in `diamondSL · Γ_Δ₆₃`. -/
theorem mem_gammaDelta_or_diamond {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 63) :
    γ ∈ gammaDelta 63 delta63 ∨ diamondSL⁻¹ * γ ∈ gammaDelta 63 delta63 := by
  let x : Gamma0 63 := ⟨γ, hγ⟩
  let d : Gamma0 63 := ⟨diamondSL, diamondSL_mem⟩
  have hd : gamma0UnitMap 63 d ∉ delta63 := fun h ↦
    diamondSL_not_mem (Subgroup.mem_map.mpr ⟨d, h, rfl⟩)
  by_cases hx : gamma0UnitMap 63 x ∈ delta63
  · exact Or.inl (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
  · right
    have hm : gamma0UnitMap 63 (d⁻¹ * x) ∈ delta63 := by
      rw [map_mul, map_inv, Subgroup.mul_mem_iff_of_index_two delta63_index, inv_mem_iff]
      exact iff_of_false hd hx
    exact Subgroup.mem_map.mpr ⟨d⁻¹ * x, hm, rfl⟩

/-- A cusp form for Γ_Δ₆₃ fixed by the diamond slash is invariant under all of Γ₀(63). -/
theorem slash_gamma0_of_slash_diamond (g : S)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL = g) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 63) :
    (g : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ γ = g := by
  rcases mem_gammaDelta_or_diamond hγ with h | h
  · exact SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ h)
  · have hs := SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem (mapGL ℝ) h)
    rw [show γ = diamondSL * (diamondSL⁻¹ * γ) by group, map_mul, SlashAction.slash_mul]
    change ((g : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL) ∣[(2 : ℤ)] _ = _
    rw [hg, hs]

/-- The `+1` eigenspace of the diamond is exactly the pullback of S₂(Γ₀(63)). -/
theorem plusSpace_eq_range_pullback : plusSpace = LinearMap.range pullback := by
  ext g
  rw [Module.End.mem_eigenspace_iff, one_smul, LinearMap.mem_range]
  constructor
  · intro hD
    have hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL = g := by rw [← D_slash, hD]
    let g0 : S0 := {
      toFun := g
      holo' := g.holo'
      slash_action_eq' := fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hu
        exact slash_gamma0_of_slash_diamond g hg ha
      zero_at_cusps' := fun {c} hc ↦ g.zero_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Group63).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z GroupZero).mp hc)) }
    exact ⟨g0, rfl⟩
  · rintro ⟨f, rfl⟩
    apply DFunLike.coe_injective
    rw [D_slash, coe_pullback]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ diamondSL_mem)

/-- The pullback identifies S₂(Γ₀(63)) with the `+1` eigenspace of the diamond. -/
def pullbackEquiv : S0 ≃ₗ[ℂ] plusSpace :=
  (LinearEquiv.ofInjective pullback pullback_injective).trans
    (LinearEquiv.ofEq _ _ plusSpace_eq_range_pullback.symm)

theorem coe_pullbackEquiv (f : S0) : (pullbackEquiv f : S) = pullback f := rfl

/-- S₂(Γ₀(63)) has dimension five, the genus of X₀(63). -/
theorem finrank_S0 : finrank ℂ S0 = 5 := by
  rw [pullbackEquiv.finrank_eq, finrank_plusSpace]

end
end Paper60.Level63.Hecke127Diamond
