import Paper60.OpusBases.T1R9.Inv
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # At most ten automorphisms on the canonical model of `X_Δ(31)`

Let `L` be a function field of genus six over `ℂ` with six independent functions `r` in `L(D)`,
`D ≥ 0`, `deg D = 10` (a basis of a canonical system), satisfying the six quadrics of
`T1R9.GeoData`, with the fifteen products `pairs` independent and `r₀ = 1`.

* An automorphism `σ` acts on `r` by an invertible matrix `A σ` up to a factor
  (`Row30.canonical_action_of_card_eq_genus`), which transports the quadrics
  (`T1R9.transport_of_act`) and acts on `Ω` by a congruence `P σ` (`T1R9.congruence`).
* `P σ` permutes the five decomposable forms `ω_k` by `π σ` (`T1R9.perm_exists`), and `π σ`
  preserves the edges of the pentagon (`T1R9.adj_perm`).
* `σ ↦ (π σ 0, π σ 1)` is injective: if `π σ`, `π τ` agree on the edge `{0, 1}` they agree
  everywhere (`pent_rigid`); then `P σ P τ⁻¹` fixes every `ω_k` up to a factor, hence every line
  `y_ij` (`T1R9.P_y`), hence is a scalar (`frame`); so `A σ` and `A τ` are proportional and
  `σ = τ` (`faithful`).

There are ten ordered edges, so `#Aut(L) ≤ 10` (`card_le`). -/

namespace Paper60.OpusBases.T1R9

open TauCeti Matrix Finset

noncomputable section

/-! ### Combinatorics of the pentagon -/

theorem adj_two : ∀ a : Fin 5, adj 1 a → a ≠ 0 → a = 2 := by decide
theorem adj_three : ∀ a : Fin 5, adj 2 a → a ≠ 1 → a = 3 := by decide
theorem adj_four : ∀ a : Fin 5, adj 3 a → a ≠ 2 → a = 4 := by decide

/-- **An automorphism of the pentagon fixing an edge pointwise is the identity.** -/
theorem pent_rigid (f : Fin 5 → Fin 5) (hf : Function.Injective f) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hadj : ∀ i j, adj i j → adj (f i) (f j)) : ∀ i, f i = i := by
  have h2 : f 2 = 2 := adj_two _ (h1 ▸ hadj 1 2 (by decide)) (fun e => by
    have := hf (e.trans h0.symm); exact absurd this (by decide))
  have h3 : f 3 = 3 := adj_three _ (h2 ▸ hadj 2 3 (by decide)) (fun e => by
    have := hf (e.trans h1.symm); exact absurd this (by decide))
  have h4 : f 4 = 4 := adj_four _ (h3 ▸ hadj 3 4 (by decide)) (fun e => by
    have := hf (e.trans h2.symm); exact absurd this (by decide))
  intro i
  fin_cases i <;> assumption

theorem adj_irrefl : ∀ i : Fin 5, ¬ adj i i := by decide

theorem card_edges : Fintype.card {p : Fin 5 × Fin 5 // adj p.1 p.2} = 10 := by decide

/-! ### A frame of lines -/

/-- **A matrix fixing every line `y_ij` is a scalar.** -/
theorem frame (Q : Matrix (Fin 5) (Fin 5) ℂ)
    (h : ∀ i j, i ≠ j → ∃ l : ℂ, Q *ᵥ yC i j = l • yC i j) : ∃ l : ℂ, Q = l • 1 := by
  set yb : Fin 5 → Fin 5 → ℂ := fun a => yC (ybas a).1 (ybas a).2
  choose lf hlf using fun a => h (ybas a).1 (ybas a).2 (ybas_ne a)
  obtain ⟨l6, hl6⟩ := h y6.1 y6.2 y6_ne
  -- the relation `dY y₆ = Σ cY_a y_a`
  have hrel : (dY : ℂ) • yC y6.1 y6.2 = ∑ a, ev (cY a) • yb a := by
    funext c
    have := congrArg ev (y6_comb c)
    rw [ev_zsmul, ev_sum] at this
    simp only [ev_mul] at this
    simpa [yb, yC, Finset.sum_apply] using this
  set Ym : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun r a => yb a r
  set YiC : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun a c => ev (YiK a c)
  have hYi : YiC * Ym = (dYi : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    ext a b
    have := congrArg ev (Y_inv a b)
    rw [ev_sum] at this
    simp only [ev_mul] at this
    simp only [Matrix.mul_apply, YiC, Ym, yb, yC, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [this]
    split_ifs <;> simp [ev_kofInt, ev_zero]
  have hdYi : (dYi : ℂ) ≠ 0 := by exact_mod_cast dYi_ne
  have hinv : Ym * ((dYi : ℂ)⁻¹ • YiC) = 1 := by
    rw [mul_eq_one_comm, Matrix.smul_mul, hYi, smul_smul, inv_mul_cancel₀ hdYi, one_smul]
  -- all the eigenvalues agree
  have hw : ∀ a, lf a = l6 := by
    have e : Ym *ᵥ (fun a => ev (cY a) * (l6 - lf a)) = 0 := by
      have h1 : Q *ᵥ ((dY : ℂ) • yC y6.1 y6.2) = ∑ a, ev (cY a) • (lf a • yb a) := by
        rw [hrel, mulVec_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [mulVec_smul, hlf a]
      rw [mulVec_smul, hl6, smul_smul, mul_comm, ← smul_smul, hrel, Finset.smul_sum] at h1
      funext r
      have := congrFun h1 r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [mulVec, dotProduct, Ym, Matrix.of_apply, Pi.zero_apply]
      rw [← sub_eq_zero] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 := congrArg (fun v => YiC *ᵥ v) e
    simp only [mulVec_mulVec, hYi, smul_mulVec, one_mulVec, mulVec_zero] at e2
    intro a
    have := congrFun e2 a
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have hc := ev_ne_zero _ (cY_inv a).2 (cY_inv a).1
    have := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdYi)).resolve_left hc
    exact (sub_eq_zero.mp this).symm
  refine ⟨l6, ?_⟩
  have hQY : Q * Ym = l6 • Ym := by
    ext r a
    have := congrFun (hlf a) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, Ym, yb, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this, hw a]
  calc Q = Q * (Ym * ((dYi : ℂ)⁻¹ • YiC)) := by rw [hinv, Matrix.mul_one]
    _ = (Q * Ym) * ((dYi : ℂ)⁻¹ • YiC) := by rw [Matrix.mul_assoc]
    _ = l6 • (Ym * ((dYi : ℂ)⁻¹ • YiC)) := by rw [hQY, Matrix.smul_mul]
    _ = l6 • 1 := by rw [hinv]

/-! ### Function fields -/

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- No proper intermediate field contains the six coordinates. -/
theorem eq_top_of_coords (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 10) (r : Fin 6 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hprod : LinearIndependent ℂ (fun a : Fin 15 => r (pairs a).1 * r (pairs a).2))
    (E : IntermediateField ℂ L) (hE : ∀ i, r i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections hL _ hprod (by simp)
    (add_nonneg hD0 hD0)
    (fun j => mul_mem_riemannRochSpace_add (hr (pairs j).1) (hr (pairs j).2))
  · norm_num [Divisor.degree_add, hD]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- Two automorphisms acting through proportional matrices are equal. -/
theorem faithful (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 10) (r : Fin 6 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (h0 : r 0 = 1)
    (hprod : LinearIndependent ℂ (fun a : Fin 15 => r (pairs a).1 * r (pairs a).2))
    {σ τ : L ≃ₐ[ℂ] L} {A A' : Matrix (Fin 6) (Fin 6) ℂ} {k k' : L} (hk' : k' ≠ 0)
    (hA : ∀ i, (∑ j, A i j • r j) = k * σ (r i)) (hA' : ∀ i, (∑ j, A' i j • r j) = k' * τ (r i))
    {u : ℂ} (hu : u ≠ 0) (hau : A = u • A') : σ = τ := by
  let c := algebraMap ℂ L u * k'
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) hk'
  have he (i : Fin 6) : k * σ (r i) = c * τ (r i) := by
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

/-! ### The count -/

/-- Proportional congruences give proportional matrices. -/
theorem prop_of_cong {A B : Matrix (Fin 6) (Fin 6) ℂ} (CA : Cong A) (CB : Cong B) {l : ℂ}
    (hl : CA.P = l • CB.P) : A = (CA.c * l ^ 2 / CB.c) • B := by
  have hx : ∀ x, A *ᵥ x = (CA.c * l ^ 2 / CB.c) • (B *ᵥ x) := by
    intro x
    apply sub_eq_zero.mp
    apply Om_inj
    rw [Om_sub, Om_smul, CA.hO, CB.hO, hl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_smul, smul_smul, ← sub_smul]
    have : CA.c * l * l - CA.c * l ^ 2 / CB.c * CB.c = 0 := by field_simp [CB.hc]; ring
    rw [this, zero_smul]
  ext i j
  have := congrFun (hx (Pi.single j 1)) i
  simpa [mulVec_single] using this

/-- **At most ten automorphisms on the canonical model of `X_Δ(31)`.** -/
theorem card_le (hL : IsFunctionField ℂ L) (hg : genus ℂ L = 6) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 10) (r : Fin 6 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ r)
    (hprod : LinearIndependent ℂ (fun a : Fin 15 => r (pairs a).1 * r (pairs a).2))
    (hQ : ∀ k, quadL (QC k) r = 0) (h0 : r 0 = 1) : Nat.card (L ≃ₐ[ℂ] L) ≤ 10 := by
  classical
  choose A k hdet hk hact using fun σ : L ≃ₐ[ℂ] L =>
    Row30.canonical_action_of_card_eq_genus hL isIntegrallyClosedIn_of_isAlgClosed
      (by simp [hg]) D (by rw [hD, hg]; norm_num) r hr hli σ
  have hT (σ : L ≃ₐ[ℂ] L) := transport_of_act hQ hprod σ (A σ) (k σ) (hact σ)
  have hC (σ : L ≃ₐ[ℂ] L) : Nonempty (Cong (A σ)) := by
    obtain ⟨c, P, hc, hP, hO⟩ := congruence (hdet σ) (hT σ)
    exact ⟨⟨c, P, hc, hP, hO⟩⟩
  let C (σ : L ≃ₐ[ℂ] L) : Cong (A σ) := (hC σ).some
  choose π μ hμ hf using fun σ => perm_exists (C σ)
  have hadj (σ : L ≃ₐ[ℂ] L) (i j : Fin 5) (hij : i ≠ j) : adj (π σ i) (π σ j) ↔ adj i j :=
    adj_perm (hdet σ) (hT σ) (C σ) (hf σ) i j hij
  let m : (L ≃ₐ[ℂ] L) → {p : Fin 5 × Fin 5 // adj p.1 p.2} := fun σ =>
    ⟨(π σ 0, π σ 1), (hadj σ 0 1 (by decide)).mpr (by decide)⟩
  have hinj : Function.Injective m := by
    intro σ τ hστ
    have e0 : π σ 0 = π τ 0 := congrArg (fun p => p.1.1) hστ
    have e1 : π σ 1 = π τ 1 := congrArg (fun p => p.1.2) hστ
    -- `π σ = π τ`
    have hπ : ∀ i, π σ i = π τ i := by
      have key := pent_rigid (fun i => (π τ).symm (π σ i))
        (fun a b e => (π σ).injective ((π τ).symm.injective e))
        (by simp only [e0, Equiv.symm_apply_apply]) (by simp only [e1, Equiv.symm_apply_apply])
        (fun i j hij => by
          have hne : i ≠ j := by rintro rfl; exact adj_irrefl i hij
          have h1 := (hadj σ i j hne).mpr hij
          have hne' : (π τ).symm (π σ i) ≠ (π τ).symm (π σ j) := fun e =>
            hne ((π σ).injective ((π τ).symm.injective e))
          rw [← hadj τ _ _ hne', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact h1)
      intro i
      exact ((π τ).symm_apply_eq).mp (key i)
    -- `R = P σ (P τ)⁻¹` fixes every `ω_i` up to a factor
    set Pσ := (C σ).P
    set Pτ := (C τ).P
    have hPτ : IsUnit Pτ.det := isUnit_iff_ne_zero.mpr (C τ).hP
    have hPτt : IsUnit (Pτᵀ).det := by rw [det_transpose]; exact hPτ
    set R := Pσ * Pτ⁻¹
    have hRdet : R.det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero (C σ).hP (isUnit_nonsing_inv_det _ hPτ).ne_zero
    have hR : ∀ i, Rᵀ * ωC i * R = (μ σ i / μ τ i) • ωC ((Equiv.refl (Fin 5)) i) := by
      intro i
      have hσ := hf σ i
      have hτ := hf τ i
      rw [hπ i] at hσ
      have hτ' : Pτ⁻¹ᵀ * ωC (π τ i) * Pτ⁻¹ = (μ τ i)⁻¹ • ωC i := by
        have e : ωC (π τ i) = (μ τ i)⁻¹ • (Pτᵀ * ωC i * Pτ) := by
          rw [hτ, smul_smul, inv_mul_cancel₀ (hμ τ i), one_smul]
        have e2 : (Pτᵀ)⁻¹ * (Pτᵀ * ωC i * Pτ) * Pτ⁻¹ = ωC i := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hPτt, Matrix.one_mul,
            Matrix.mul_assoc, mul_nonsing_inv _ hPτ, Matrix.mul_one]
        rw [e, transpose_nonsing_inv, Matrix.mul_smul, Matrix.smul_mul, e2]
      calc Rᵀ * ωC i * R = Pτ⁻¹ᵀ * (Pσᵀ * ωC i * Pσ) * Pτ⁻¹ := by
            simp only [R, transpose_mul, Matrix.mul_assoc]
        _ = Pτ⁻¹ᵀ * (μ σ i • ωC (π τ i)) * Pτ⁻¹ := by rw [hσ]
        _ = μ σ i • (Pτ⁻¹ᵀ * ωC (π τ i) * Pτ⁻¹) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (μ σ i / μ τ i) • ωC ((Equiv.refl (Fin 5)) i) := by
            rw [hτ', smul_smul, div_eq_mul_inv]
            rfl
    obtain ⟨l, hl⟩ := frame R fun i j hij => by
      obtain ⟨l, -, e⟩ := P_y hRdet hR i j hij
      exact ⟨l, by simpa using e⟩
    have hPl : Pσ = l • Pτ := by
      calc Pσ = R * Pτ := by
            simp only [R, Matrix.mul_assoc, nonsing_inv_mul _ hPτ, Matrix.mul_one]
        _ = l • Pτ := by rw [hl, Matrix.smul_mul, Matrix.one_mul]
    have hl0 : l ≠ 0 := by
      rintro rfl
      have h' : Pσ.det ≠ 0 := (C σ).hP
      rw [hPl, zero_smul, det_zero] at h'
      exact h' rfl
    have hAA := prop_of_cong (C σ) (C τ) hPl
    exact faithful hL hD0 hD r hr h0 hprod (hk τ) (hact σ) (hact τ)
      (div_ne_zero (mul_ne_zero (C σ).hc (pow_ne_zero 2 hl0)) (C τ).hc) hAA
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card {p : Fin 5 × Fin 5 // adj p.1 p.2} :=
        Nat.card_le_card_of_injective m hinj
    _ = 10 := by rw [Nat.card_eq_fintype_card, card_edges]

end

end Paper60.OpusBases.T1R9
