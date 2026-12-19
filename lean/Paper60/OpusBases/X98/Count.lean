import Paper60.OpusBases.X98.Stab
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # At most four automorphisms on the canonical model of X₀(98)

Let `L` be a function field of genus seven over `ℂ` with seven independent functions `r` in
`L(D)`, `D ≥ 0`, `deg D = 12` (a basis of a canonical system), satisfying the ten quadrics of
`X98.QData`, with the eighteen products `pairs` independent and `r₆ = 1`.

* An automorphism `σ` acts on `r` by an invertible matrix `A σ` up to a factor
  (`Row30.canonical_action_of_card_eq_genus`), and `A σ` transports the quadrics
  (`X98.Quad.transport_of_act`).
* `A σ` maps `P₀` to a multiple of some `P_m` (`X98.Points.image_P`); call `m σ` the index.
* If `m σ = m τ`, then `(A τ)⁻¹ A σ` is a transport fixing `P₀`, hence a scalar
  (`X98.Stab.stab_scalar`), and `σ = τ` (`faithful`: the factor is fixed by `r₆ = 1`, and no proper
  subfield contains the `rᵢ` since eighteen independent products in `L(2D)` need `deg 2D ≥ 34`).

Hence `#Aut(L) ≤ 4` (`card_le`). -/

namespace Paper60.OpusBases.X98

open TauCeti Matrix

noncomputable section

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- No proper intermediate field contains the seven coordinates. -/
theorem eq_top_of_coords (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 12) (r : Fin 7 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hprod : LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2))
    (E : IntermediateField ℂ L) (hE : ∀ i, r i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections hL _ hprod (by simp)
    (add_nonneg hD0 hD0)
    (fun j => mul_mem_riemannRochSpace_add (hr (pairs j).1) (hr (pairs j).2))
  · norm_num [Divisor.degree_add, hD]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- Two automorphisms acting through proportional matrices are equal. -/
theorem faithful (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 12) (r : Fin 7 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (h6 : r 6 = 1)
    (hprod : LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2))
    {σ τ : L ≃ₐ[ℂ] L} {A A' : Matrix (Fin 7) (Fin 7) ℂ} {k k' : L} (hk' : k' ≠ 0)
    (hA : ∀ i, (∑ j, A i j • r j) = k * σ (r i)) (hA' : ∀ i, (∑ j, A' i j • r j) = k' * τ (r i))
    {u : ℂ} (hu : u ≠ 0) (hau : A = u • A') : σ = τ := by
  let c := algebraMap ℂ L u * k'
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) hk'
  have he (i : Fin 7) : k * σ (r i) = c * τ (r i) := by
    rw [← hA, hau]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hA']
    rw [Algebra.smul_def, ← mul_assoc]
  have hs : k = c := by simpa only [h6, map_one, mul_one] using he 6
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

/-- **At most four automorphisms on the canonical model of X₀(98).** -/
theorem card_le (hL : IsFunctionField ℂ L) (hg : genus ℂ L = 7) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 12) (r : Fin 7 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ r)
    (hprod : LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2))
    (hQ : ∀ k, quadL (QC k) r = 0) (h6 : r 6 = 1) : Nat.card (L ≃ₐ[ℂ] L) ≤ 4 := by
  classical
  choose A k hdet hk hact using fun σ : L ≃ₐ[ℂ] L =>
    Row30.canonical_action_of_card_eq_genus hL isIntegrallyClosedIn_of_isAlgClosed
      (by simp [hg]) D (by rw [hD, hg]; norm_num) r hr hli σ
  have hT (σ : L ≃ₐ[ℂ] L) := transport_of_act hQ hprod σ (A σ) (k σ) (hact σ)
  choose m c hc hm using fun σ => image_P (hdet σ) (hT σ) 0
  have hinj : Function.Injective m := by
    intro σ τ h
    have hτu : IsUnit (A τ).det := isUnit_iff_ne_zero.mpr (hdet τ)
    set B := (A τ)⁻¹ * A σ
    have hB : B.det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero (isUnit_nonsing_inv_det _ hτu).ne_zero (hdet σ)
    have hTB := ((hT τ).inv (hdet τ)).mul (hT σ)
    have hBP : B *ᵥ P 0 = (c σ / c τ) • P 0 := by
      have h1 : (A τ)⁻¹ *ᵥ P (m τ) = (c τ)⁻¹ • P 0 := by
        have := congrArg (fun v => (c τ)⁻¹ • ((A τ)⁻¹ *ᵥ v)) (hm τ)
        simp only [mulVec_mulVec, nonsing_inv_mul _ hτu, one_mulVec, mulVec_smul, smul_smul,
          inv_mul_cancel₀ (hc τ), one_smul] at this
        exact this.symm
      rw [← mulVec_mulVec, hm σ, h, mulVec_smul, h1, smul_smul, div_eq_mul_inv]
    obtain ⟨μ, hμ⟩ := stab_scalar hB hTB hBP
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hμ
      exact hB (by rw [hμ]; exact det_zero)
    refine faithful hL hD0 hD r hr h6 hprod (hk τ) (hact σ) (hact τ) hμ0 ?_
    calc A σ = A τ * B := by
          simp only [B, ← Matrix.mul_assoc, mul_nonsing_inv _ hτu, Matrix.one_mul]
      _ = μ • A τ := by rw [hμ, Matrix.mul_smul, Matrix.mul_one]
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card (Fin 4) := Nat.card_le_card_of_injective m hinj
    _ = 4 := by simp

end

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.faithful
#print axioms Paper60.OpusBases.X98.card_le
