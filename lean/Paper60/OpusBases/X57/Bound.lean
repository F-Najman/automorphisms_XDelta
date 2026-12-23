import Paper60.OpusBases.X57.Classify
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # At most four automorphisms on the canonical model of X₀(57)

Let `L` be a function field of genus five over `ℂ` with five independent functions `r` in `L(D)`,
`D ≥ 0`, `deg D = 8` (a basis of a canonical system), satisfying the three quadrics of `X57.Net`,
with the twelve products `pairs12` independent and `r₀ = 1`.

* An automorphism `σ` acts on `r` by a matrix `A` up to a factor
  (`Row30.canonical_action`), which maps the net to itself (`net_transport`), so `A` is a nonzero
  multiple of one of the four matrices `M k` (`classify`).
* `faithful`: if two automorphisms have proportional matrices they agree on the `rᵢ` (the factor
  is fixed by `r₀ = 1`), and no proper subfield contains the `rᵢ`: twelve independent products in
  `L(2D)` would need `deg 2D ≥ 22`, but `deg 2D = 16`.

Hence `#Aut(L) ≤ 4` (`card_le`). -/

namespace Paper60.OpusBases.X57

open TauCeti Matrix

noncomputable section

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- No proper intermediate field contains the five coordinates. -/
theorem eq_top_of_coords (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 8) (r : Fin 5 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hprod : LinearIndependent ℂ (fun a : Fin 12 => r (pairs12 a).1 * r (pairs12 a).2))
    (E : IntermediateField ℂ L) (hE : ∀ i, r i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections hL _ hprod (by simp)
    (add_nonneg hD0 hD0)
    (fun j => mul_mem_riemannRochSpace_add (hr (pairs12 j).1) (hr (pairs12 j).2))
  · norm_num [Divisor.degree_add, hD]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- Two automorphisms acting through proportional matrices are equal. -/
theorem faithful (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 8) (r : Fin 5 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (h0 : r 0 = 1)
    (hprod : LinearIndependent ℂ (fun a : Fin 12 => r (pairs12 a).1 * r (pairs12 a).2))
    {σ τ : L ≃ₐ[ℂ] L} {A A' : Row30.M5} {k k' : L} (hk' : k' ≠ 0)
    (hA : ∀ i, (∑ j, A i j • r j) = k * σ (r i)) (hA' : ∀ i, (∑ j, A' i j • r j) = k' * τ (r i))
    {u : ℂ} (hu : u ≠ 0) (hau : A = u • A') : σ = τ := by
  let c := algebraMap ℂ L u * k'
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) hk'
  have he (i : Fin 5) : k * σ (r i) = c * τ (r i) := by
    rw [← hA, hau]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hA']
    rw [Algebra.smul_def, ← mul_assoc]
  have hs : k = c := by simpa only [h0, map_one, mul_one] using he 0
  let E : IntermediateField ℂ L :=
    (AlgHom.equalizer (σ : L →ₐ[ℂ] L) (τ : L →ₐ[ℂ] L)).toIntermediateField fun t ht => by
      simp only [AlgHom.mem_equalizer, map_inv₀] at ht ⊢
      rw [ht]
  have ht : E = ⊤ := eq_top_of_coords hL hD0 hD r hr hprod E fun i => by
    change σ (r i) = τ (r i)
    exact mul_left_cancel₀ hc (by rw [← hs, he i, hs])
  apply AlgEquiv.ext
  intro t
  change t ∈ E
  rw [ht]
  exact IntermediateField.mem_top

/-- **At most four automorphisms on the canonical model of X₀(57).** -/
theorem card_le (hL : IsFunctionField ℂ L) (hg : genus ℂ L = 5) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 8) (r : Fin 5 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ r)
    (hprod : LinearIndependent ℂ (fun a : Fin 12 => r (pairs12 a).1 * r (pairs12 a).2))
    (hq : quadrics r) (h0 : r 0 = 1) : Nat.card (L ≃ₐ[ℂ] L) ≤ 4 := by
  classical
  have hact (σ : L ≃ₐ[ℂ] L) := Row30.canonical_action hL hg D hD r hr hli σ
  choose A k hdet hk hA using hact
  have hcl (σ : L ≃ₐ[ℂ] L) : ∃ m : Fin 4, ∃ u : ℂ, u ≠ 0 ∧ A σ = u • M m := by
    obtain ⟨B, -, hB⟩ := net_transport r (quad_net r hq)
      (fun E hs he => quad_complete r hq hprod E hs he) σ (A σ) (hdet σ) (k σ) (hA σ)
    exact classify (hdet σ) hB
  choose m u hu hAu using hcl
  have hinj : Function.Injective m := by
    intro σ τ h
    refine faithful hL hD0 hD r hr h0 hprod (hk τ) (hA σ) (hA τ)
      (div_ne_zero (hu σ) (hu τ)) ?_
    rw [hAu σ, hAu τ, h, smul_smul, div_mul_cancel₀ _ (hu τ)]
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card (Fin 4) := Nat.card_le_card_of_injective m hinj
    _ = 4 := by simp

end

end Paper60.OpusBases.X57

#print axioms Paper60.OpusBases.X57.faithful
#print axioms Paper60.OpusBases.X57.card_le
