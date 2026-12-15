import Paper60.Row40.Net
import Paper60.Row40.Poles
import Paper60.Level63CanonicalFieldGeneration

/-! # Faithfulness of the canonical action at level 40

A subfield containing the five coordinates contains twelve independent
products whose poles are bounded by a divisor of degree sixteen. An extension
of degree at least two would force this degree to be at least twenty-two.
The second coordinate equals one and fixes the scalar in the projective action.
-/

namespace Paper60.Row40

open TauCeti TauCeti.RiemannSurface

noncomputable section

local instance : CompactSpace Y :=
  (gammaDelta 40 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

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

/-- Two automorphisms inducing the same projective action agree on the
meromorphic function field. -/
theorem faithful (x : Fin 5 → L) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (h1 : x 1 = 1)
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
  have hs : k σ = c := by simpa only [h1, map_one, mul_one] using he 1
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
end Paper60.Row40
