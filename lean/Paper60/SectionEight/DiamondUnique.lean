import Paper60.AutomorphismLiftingWork.PlaceStab
import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo

/-! # Uniqueness of the bielliptic involution in genus six

Two distinct subfields of index two generate the whole function field.
If both have genus one, Castelnuovo's inequality bounds the genus by five.
-/

namespace Paper60.SectionEight.DiamondUnique

open TauCeti TauCeti.RiemannSurface Paper60.PlaceStab Subgroup
open scoped Manifold ContDiff

private theorem subfields_eq {F : Type} [Field F] [Algebra ℂ F]
    (hF : IsFunctionField ℂ F) (hg : TauCeti.genus ℂ F = 6)
    {E K : IntermediateField ℂ F} [FiniteDimensional E F] [FiniteDimensional K F]
    (he : Module.finrank E F = 2) (hk : Module.finrank K F = 2)
    (hge : TauCeti.genus ℂ E = 1) (hgk : TauCeti.genus ℂ K = 1) : E = K := by
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime E F (by rw [he]; decide)
  rcases hs.eq_bot_or_eq_top (IntermediateField.adjoin E (Set.range (algebraMap K F))) with
    hbot | htop
  · have hle : K ≤ E := by
      intro x hx
      obtain ⟨y, rfl⟩ := IntermediateField.adjoin_eq_bot_iff.mp hbot
        (show x ∈ Set.range (algebraMap K F) from ⟨⟨x, hx⟩, rfl⟩)
      exact y.property
    exact (IntermediateField.eq_of_le_of_finrank_eq' hle (hk.trans he.symm)).symm
  · have h := genus_le_finrank_mul_genus_add_finrank_mul_genus_add_of_perfectField
      hF isIntegrallyClosedIn_of_isAlgClosed htop
    rw [hg, he, hk, hge, hgk] at h
    omega

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

/-- In genus six any two involutions with genus-one fixed fields coincide. -/
theorem unique (hg : TauCeti.genus ℂ FX = 6) (u v : B) (hu : orderOf u = 2)
    (hv : orderOf v = 2)
    (hgu : TauCeti.genus ℂ (IntermediateField.fixedField
      ((zpowers u).map autField.toMonoidHom)) = 1)
    (hgv : TauCeti.genus ℂ (IntermediateField.fixedField
      ((zpowers v).map autField.toMonoidHom)) = 1) : u = v := by
  classical
  let U := (zpowers u).map autField.toMonoidHom
  let V := (zpowers v).map autField.toMonoidHom
  have hU : Nat.card U = 2 := by
    rw [show Nat.card U = Nat.card (zpowers u) from card_map_of_injective autField.injective,
      Nat.card_zpowers, hu]
  have hV : Nat.card V = 2 := by
    rw [show Nat.card V = Nat.card (zpowers v) from card_map_of_injective autField.injective,
      Nat.card_zpowers, hv]
  have : Finite U := Nat.finite_of_card_ne_zero (by omega)
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hfix : IntermediateField.fixedField U = IntermediateField.fixedField V :=
    subfields_eq MeromorphicFunction.isFunctionField hg
      ((IsGaloisGroup.card_eq_finrank U _ FX).symm.trans hU)
      ((IsGaloisGroup.card_eq_finrank V _ FX).symm.trans hV) hgu hgv
  have hUV : U = V := by
    rw [← fixingSubgroup_fixedField_eq U, hfix, fixingSubgroup_fixedField_eq V]
  have hz : zpowers u = zpowers v :=
    Subgroup.map_injective (f := autField.toMonoidHom) autField.injective hUV
  have hm : u ∈ zpowers v := hz ▸ mem_zpowers u
  have hf : IsOfFinOrder v := orderOf_ne_zero_iff.mp (by omega)
  rw [hf.mem_zpowers_iff_mem_range_orderOf, hv] at hm
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  have hi' : i < 2 := Finset.mem_range.mp hi
  interval_cases i
  · rw [← he, pow_zero, orderOf_one] at hu
    contradiction
  · simpa only [pow_one] using he.symm

end Paper60.SectionEight.DiamondUnique
