import Paper60.Row30.Canonical
import Paper60.OpusBases.X56.Sections
import Paper60.OpusBases.X56.Transport
import Paper60.OpusBases.X56.Disc
import Paper60.OpusBases.X56.NetBound
import Paper60.Level63CanonicalFieldGeneration
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Genera
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(56)

The five weight-two sections `rᵢ = yᵢ/e₃` are canonical coordinates. Every automorphism acts
on them projectively (`Row30.canonical_action`). It is determined by this action, because the
twelve independent products in `pairs` generate the function field and `r₄ = 1` fixes the scalar.
It transports the net of quadrics, since the three quadrics span all quadratic relations. On the
parameter plane there are at most two projectivities (`Disc`), and the common kernel has at most
eight elements (`Kernel`). The sixteen modular automorphisms realize the bound.
-/

namespace Paper60.OpusBases.X56
open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L56 = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus56)

theorem finite_field : Finite (L56 ≃ₐ[ℂ] L56) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)
attribute [local instance] finite_field

/-- No proper intermediate field contains the five coordinates. -/
theorem eq_top_of_products (x : Fin 5 → L56) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (E : IntermediateField ℂ L56) (hE : ∀ i, x i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField
    _ hli (by simp) (add_nonneg poles_nonneg poles_nonneg)
    (fun j => mul_mem_riemannRochSpace_add (hm (pairs j).1) (hm (pairs j).2))
  · norm_num [Divisor.degree_add, poles_degree]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- Two automorphisms inducing the same projective action agree. -/
theorem faithful (x : Fin 5 → L56) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (h1 : x 4 = 1)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (A : (L56 ≃ₐ[ℂ] L56) → M5) (k : (L56 ≃ₐ[ℂ] L56) → L56)
    (hk : ∀ σ, k σ ≠ 0) (hact : ∀ σ i, (∑ j, A σ i j • x j) = k σ * σ (x i))
    (σ τ : L56 ≃ₐ[ℂ] L56) (u : ℂ) (hu : u ≠ 0) (hau : A σ = u • A τ) : σ = τ := by
  let c := algebraMap ℂ L56 u * k τ
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) (hk τ)
  have he (i : Fin 5) : k σ * σ (x i) = c * τ (x i) := by
    rw [← hact, hau]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hact]
    rw [Algebra.smul_def, ← mul_assoc]
  have hs : k σ = c := by simpa only [h1, map_one, mul_one] using he 4
  let E : IntermediateField ℂ L56 :=
    (AlgHom.equalizer (σ : L56 →ₐ[ℂ] L56) (τ : L56 →ₐ[ℂ] L56)).toIntermediateField fun t ht => by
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

/-- The upper bound on the function-field automorphism group of X₀(56). -/
theorem field_bound : Nat.card (L56 ≃ₐ[ℂ] L56) ≤ 16 := by
  choose A k ha hk hact using Row30.canonical_action MeromorphicFunction.isFunctionField
    genus_field poles poles_degree r r_mem r_independent
  apply card_le_sixteen discLabel discLabel_eq A ha
    (faithful r r_mem r_normalized products_r_independent A k hk hact)
  intro σ
  exact net_transport r (quad_net r r_quadrics)
    (quad_complete r r_quadrics products_r_independent) σ (A σ) (ha σ) (k σ) (hact σ)

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(56)| = 16** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 16 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular56]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  rw [X0Batch.modular56, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 56.** X₀(56) has genus five and exactly sixteen analytic
automorphisms, all modular. -/
theorem full56 : X0Batch.Full 56 5 16 :=
  ⟨X0Batch.genus56, card_aut, all_modular⟩

end
end Paper60.OpusBases.X56

#print axioms Paper60.OpusBases.X56.full56
