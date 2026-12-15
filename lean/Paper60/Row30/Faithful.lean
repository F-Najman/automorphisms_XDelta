import Paper60.Row30.Pairs
import Paper60.Row30.Poles
import Paper60.Level63CanonicalFieldGeneration

/-! # Faithfulness of the canonical action at level 30

A subfield containing the five coordinates contains twelve independent
products whose poles are bounded by a divisor of degree sixteen. An extension
of degree at least two would force this degree to be at least twenty-two.
A constant linear combination of the coordinates fixes the common scalar in
the projective action.
-/

namespace Paper60.Row30

open SectionEight.Thirty (Y)
open TauCeti TauCeti.RiemannSurface

noncomputable section

local instance : CompactSpace Y :=
  (gammaDelta 30 SectionEight.ThirtyCovers.D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "L" => MeromorphicFunction Y

/-- No proper intermediate field contains the five coordinates. -/
theorem eq_top_of_products (x : Fin 5 → L) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (E : IntermediateField ℂ L) (hE : ∀ i, x i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField
    _ hli (by simp) (add_nonneg poles_nonneg poles_nonneg)
    (fun j => mul_mem_riemannRochSpace_add (hm (pairs j).1) (hm (pairs j).2))
  · norm_num [Divisor.degree_add, poles_degree]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- The chosen constant linear combination of the five coordinates determines
the scale factor in a linear relation between two pullbacks. -/
private theorem eq_factor (x : Fin 5 → L)
    (h1 : x 0 - 3 * x 1 + x 2 + 3 * x 3 - x 4 = 12)
    (σ τ : L ≃ₐ[ℂ] L) (a b : L) (h : ∀ i, a * σ (x i) = b * τ (x i)) : a = b := by
  have he (ρ : L ≃ₐ[ℂ] L) :
      ρ (x 0) - 3 * ρ (x 1) + ρ (x 2) + 3 * ρ (x 3) - ρ (x 4) = 12 := by
    simpa only [map_sub, map_add, map_mul, map_ofNat] using congrArg ρ h1
  have h12 : (12 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap ℂ L)).mpr (by norm_num : (12 : ℂ) ≠ 0)
  apply mul_right_cancel₀ h12
  calc
    _ = a * (σ (x 0) - 3 * σ (x 1) + σ (x 2) + 3 * σ (x 3) - σ (x 4)) := by rw [he]
    _ = b * (τ (x 0) - 3 * τ (x 1) + τ (x 2) + 3 * τ (x 3) - τ (x 4)) := by
      linear_combination h 0 - 3 * h 1 + h 2 + 3 * h 3 - h 4
    _ = b * 12 := by rw [he]

/-- Two automorphisms inducing the same projective action agree on the
meromorphic function field. -/
theorem faithful (x : Fin 5 → L) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (h1 : x 0 - 3 * x 1 + x 2 + 3 * x 3 - x 4 = 12)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (A : (L ≃ₐ[ℂ] L) → M5) (k : (L ≃ₐ[ℂ] L) → L)
    (hk : ∀ σ, k σ ≠ 0) (hact : ∀ σ i, (∑ j, A σ i j • x j) = k σ * σ (x i))
    (σ τ : L ≃ₐ[ℂ] L) (u : ℂ) (hu : u ≠ 0) (hau : A σ = u • A τ) : σ = τ := by
  let c := algebraMap ℂ L u * k τ
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) (hk τ)
  have he (i : Fin 5) : k σ * σ (x i) = c * τ (x i) := by
    rw [← hact, hau]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hact]
    rw [Algebra.smul_def, ← mul_assoc]
  have hs := eq_factor x h1 σ τ _ _ he
  let E : IntermediateField ℂ L :=
    (AlgHom.equalizer (σ : L →ₐ[ℂ] L) (τ : L →ₐ[ℂ] L)).toIntermediateField fun t ht => by
      simp only [AlgHom.mem_equalizer, map_inv₀] at ht ⊢
      rw [ht]
  have ht : E = ⊤ := eq_top_of_products x hm hli E fun i => by
    change σ (x i) = τ (x i)
    exact mul_left_cancel₀ hc (by rw [← hs, he i, hs])
  apply AlgEquiv.ext
  intro t
  change t ∈ E
  rw [ht]
  exact IntermediateField.mem_top

end
end Paper60.Row30
