import Check69Model
import Paper60.Level63CanonicalFieldGeneration
import Paper60.X13ModelWork.SexticExtension.Result
import Paper60.X0Batch.Cover69

/-! # Four independent functions in the canonical linear system bound the degree of t -/

namespace Paper60.OpusBases.X69.Model

open TauCeti TauCeti.RiemannSurface Polynomial
open scoped IntermediateField
noncomputable section

local instance : CompactSpace (Analytic.Curve H) :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType (Analytic.Curve H) :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem transcendental_t : Transcendental ℂ t := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  apply W2.rho_notMem_range w_ne
  intro κ he
  have hc : cf 2 3 (sectionMF 1) = (jet 1 3 : ℂ) := tab 1 3 (by decide)
  have hz : cf 2 3 (sectionMF 0) = (jet 0 3 : ℂ) := tab 0 3 (by decide)
  have h1 : jet 1 3 = 1 := by decide +kernel
  have h0 : jet 0 3 = 0 := by decide +kernel
  unfold sectionMF at hc hz
  rw [he, map_smul, map_smul, hz, h0, h1] at hc
  simp at hc

theorem independent_powers {K : Type*} [Field K] [Algebra ℂ K] {s : K}
    (hs : Transcendental ℂ s) :
    LinearIndependent ℂ (fun i : ℕ => s^i) := by
  have hh := (basisMonomials ℂ).linearIndependent.map' (aeval s).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hs))
  simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow, Function.comp_def,
    AlgHom.toLinearMap_apply, map_pow, aeval_X] using hh

theorem degree_le_four : Module.finrank ℂ⟮t⟯ L ≤ 4 := by
  let hf : IsFunctionField ℂ L := MeromorphicFunction.isFunctionField
  let : FiniteDimensional ℂ⟮t⟯ L := hf.finiteDimensional_adjoin transcendental_t
  let x (i : Fin 4) : ℂ⟮t⟯ :=
    ⟨t^i.val, pow_mem (IntermediateField.mem_adjoin_simple_self ℂ t) _⟩
  have hx : LinearIndependent ℂ x :=
    LinearIndependent.of_comp ℂ⟮t⟯.val.toLinearMap
      ((independent_powers transcendental_t).comp Fin.val Fin.val_injective)
  have hm (i : Fin 4) :
      algebraMap ℂ⟮t⟯ L (x i) ∈ riemannRochSpace (W2.canDiv (sectionForm 0) w_ne) := by
    change t^i.val ∈ _
    have h (j : Fin 7) : r j ∈ riemannRochSpace (W2.canDiv (sectionForm 0) w_ne) :=
      W2.rho_mem w_ne (sectionForm j)
    fin_cases i
    · simpa [r_zero] using h 0
    · simpa [t] using h 1
    · simpa [model.1] using h 2
    · simpa [model.2.1] using h 3
  have hd := degree_bound_for_independent_sections hf x hx (W2.canDiv_nonneg w_ne) hm
  rw [W2.degree_canDiv, X0Batch.Cover69.base_genus, Fintype.card_fin] at hd
  norm_num at hd
  omega

end
end Paper60.OpusBases.X69.Model

#print axioms Paper60.OpusBases.X69.Model.transcendental_t
#print axioms Paper60.OpusBases.X69.Model.degree_le_four
