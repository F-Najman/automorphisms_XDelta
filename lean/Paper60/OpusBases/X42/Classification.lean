import Paper60.Row30.Canonical
import Paper60.OpusBases.X42.Sections
import Paper60.OpusBases.X42.Transport
import Paper60.OpusBases.X42.Disc
import Paper60.OpusBases.X42.NetBound
import Paper60.Level63CanonicalFieldGeneration
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Genera
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(42)

The five weight-two sections `rᵢ = yᵢ/e₂` are canonical coordinates. Every automorphism acts
on them projectively (`Row30.canonical_action`). It is determined by this action, because the
twelve independent products in `pairs` generate the function field and `r₁ − r₂ = 6` fixes the
scalar. It transports the net of quadrics, since the three quadrics span all quadratic
relations. On the parameter plane there are at most two projectivities (`Disc`), and the common
kernel has at most four elements (`Kernel`). The eight modular automorphisms realize the bound.
-/

namespace Paper60.OpusBases.X42
open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L42 = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus42)

theorem finite_field : Finite (L42 ≃ₐ[ℂ] L42) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)
attribute [local instance] finite_field

/-- No proper intermediate field contains the five coordinates. -/
theorem eq_top_of_products (x : Fin 5 → L42) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (E : IntermediateField ℂ L42) (hE : ∀ i, x i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField
    _ hli (by simp) (add_nonneg poles_nonneg poles_nonneg)
    (fun j => mul_mem_riemannRochSpace_add (hm (pairs j).1) (hm (pairs j).2))
  · norm_num [Divisor.degree_add, poles_degree]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- Two automorphisms inducing the same projective action agree. -/
theorem faithful (x : Fin 5 → L42) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (h1 : x 1 - x 2 = 6)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (A : (L42 ≃ₐ[ℂ] L42) → M5) (k : (L42 ≃ₐ[ℂ] L42) → L42)
    (hk : ∀ σ, k σ ≠ 0) (hact : ∀ σ i, (∑ j, A σ i j • x j) = k σ * σ (x i))
    (σ τ : L42 ≃ₐ[ℂ] L42) (u : ℂ) (hu : u ≠ 0) (hau : A σ = u • A τ) : σ = τ := by
  let c := algebraMap ℂ L42 u * k τ
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) (hk τ)
  have he (i : Fin 5) : k σ * σ (x i) = c * τ (x i) := by
    rw [← hact, hau]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hact]
    rw [Algebra.smul_def, ← mul_assoc]
  have h6 : (6 : L42) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap ℂ L42)).mpr (by norm_num : (6 : ℂ) ≠ 0)
  have hs : k σ = c := by
    apply mul_right_cancel₀ h6
    have hσ : σ (x 1) - σ (x 2) = 6 := by rw [← map_sub, h1, map_ofNat]
    have hτ : τ (x 1) - τ (x 2) = 6 := by rw [← map_sub, h1, map_ofNat]
    linear_combination he 1 - he 2 - k σ * hσ + c * hτ
  let E : IntermediateField ℂ L42 :=
    (AlgHom.equalizer (σ : L42 →ₐ[ℂ] L42) (τ : L42 →ₐ[ℂ] L42)).toIntermediateField fun t ht => by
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

/-- The upper bound on the function-field automorphism group of X₀(42). -/
theorem field_bound : Nat.card (L42 ≃ₐ[ℂ] L42) ≤ 8 := by
  choose A k ha hk hact using Row30.canonical_action MeromorphicFunction.isFunctionField
    genus_field poles poles_degree r r_mem r_independent
  apply card_le_eight discLabel discLabel_eq A ha
    (faithful r r_mem r_normalized products_r_independent A k hk hact)
  intro σ
  exact net_transport r (quad_net r r_quadrics)
    (quad_complete r r_quadrics products_r_independent) σ (A σ) (ha σ) (k σ) (hact σ)

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(42)| = 8** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 8 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular42]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  rw [X0Batch.modular42, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 42.** X₀(42) has genus five and exactly eight analytic
automorphisms, all modular. -/
theorem full42 : X0Batch.Full 42 5 8 :=
  ⟨X0Batch.genus42, card_aut, all_modular⟩

end
end Paper60.OpusBases.X42

#print axioms Paper60.OpusBases.X42.full42
