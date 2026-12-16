import Paper60.OpusBases.Genus4.Classify

/-! # The bicyclic bound with the generation hypotheses stated directly

`card_le_bicyclic_gen` is `card_le_bicyclic` where the nine independent products and the constant
coordinate are replaced by their two consequences used in the proof: every intermediate field
containing the coordinates is `⊤`, and `r₀ ∈ ℂ(w, t)`. This allows coordinates obtained by an
invertible change from a basis with independent products. -/

namespace Paper60.OpusBases.Genus4

open TauCeti Polynomial Paper60.OpusBases.X54 Paper60.OpusFour.Mobius
open scoped IntermediateField

noncomputable section

variable {L : Type*} [Field L] [Algebra ℂ L]

local notation "ι" => algebraMap ℂ L

set_option maxHeartbeats 1000000 in
/-- **The bound `#Aut ≤ 2 · 3 · s`**, with the generation hypotheses stated directly. -/
theorem card_le_bicyclic_gen [Finite (L ≃ₐ[ℂ] L)] (hL : IsFunctionField ℂ L)
    (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 4) {D : Divisor ℂ L}
    (hD : Divisor.degree D = 6) (r : Fin 4 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ r)
    (htop : ∀ K : IntermediateField ℂ L, (∀ i, r i ∈ K) → K = ⊤)
    {α β γ ρ : ℂ} (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    (hquad : r 0 * r 3 = r 1 * r 2)
    (hcub : r 3 ^ 3 - ι α * r 1 ^ 3 + ι β * r 2 ^ 3 - ι (β * γ) * r 0 ^ 3 = 0)
    (h0K : r 0 ∈ ℂ⟮r 2 / r 0, r 1 / r 0⟯)
    (P : ℤ[X]) (p : ℕ) [Fact p.Prime] (hmon : P.Monic) (s₁ s₂ s₃ : ZMod p)
    (rest : List (ZMod p)) (hS : (s₁ :: s₂ :: s₃ :: rest).Nodup)
    (hlen : (s₁ :: s₂ :: s₃ :: rest).length = P.natDegree)
    (hroots : ∀ s ∈ s₁ :: s₂ :: s₃ :: rest, (P.map (Int.castRingHom (ZMod p))).IsRoot s)
    (hProot : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z ↔ z ^ 3 = α ∨ z ^ 3 = γ) :
    Nat.card (L ≃ₐ[ℂ] L) ≤ 2 * (3 * stabCountF (s₁ :: s₂ :: s₃ :: rest)) := by
  have h0 : r 0 ≠ 0 := hli.ne_zero 0
  set t := r 1 / r 0 with htdef
  set w := r 2 / r 0 with hwdef
  have e1 : r 1 = t * r 0 := by rw [htdef, div_mul_cancel₀ _ h0]
  have e2 : r 2 = w * r 0 := by rw [hwdef, div_mul_cancel₀ _ h0]
  have e3 : r 3 = t * w * r 0 := by
    apply mul_left_cancel₀ h0
    rw [hquad, e1, e2]; ring
  have hw : Transcendental ℂ w := not_alg_of_indep hli (by decide) w e2
  have hcurve : t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ) = 0 := by
    rw [e1, e2, e3, map_mul] at hcub
    have : (t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ)) * r 0 ^ 3 = 0 := by
      linear_combination hcub
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 h0)
  have htnm := t_not_mem hβ hαγ hρ hρ0 hw hcurve
  have htt : Transcendental ℂ t :=
    X13ModelWork.SexticExtension.transcendental_of_notMem_range fun ⟨c, hc⟩ ↦
      htnm (hc ▸ IntermediateField.algebraMap_mem _ c)
  -- generation
  have hmemt : t ∈ ℂ⟮w, t⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hmemw : w ∈ ℂ⟮w, t⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hr0 : r 0 ∈ ℂ⟮w, t⟯ := h0K
  have hgen : ℂ⟮w, t⟯ = ⊤ := by
    apply htop
    intro i
    fin_cases i
    · exact hr0
    · change r 1 ∈ _; rw [e1]; exact mul_mem hmemt hr0
    · change r 2 ∈ _; rw [e2]; exact mul_mem hmemw hr0
    · change r 3 ∈ _; rw [e3]; exact mul_mem (mul_mem hmemt hmemw) hr0
  -- the branch points
  obtain ⟨R, hRnd, hR', -, h3, himg⟩ := Lift.ncard_images_le_of_split P p hmon s₁ s₂ s₃ rest hS
    hlen hroots
  have hR : ∀ z, z ∈ R ↔ z ^ 3 = α ∨ z ^ 3 = γ := fun z ↦ (hR' z).symm.trans (hProot z)
  -- every automorphism preserves or exchanges the rulings
  have dich (σ : L ≃ₐ[ℂ] L) : MobAct w hw R σ ∨ ℂ⟮σ t⟯ = ℂ⟮w⟯ := by
    obtain ⟨A, k, -, hk, hact⟩ := Row30.canonical_action_of_card_eq_genus hL hex
      (by simp [hg]) D (by rw [hD, hg]; norm_num) r hr hli σ
    have hl (i : Fin 4) : k * σ (r i) = ell (A i) t w * r 0 := by
      rw [← hact i, Fin.sum_univ_four, e1, e2, e3, ell]
      simp only [Algebra.smul_def]
      ring
    have hσ0 : σ (r 0) ≠ 0 := (map_ne_zero σ).mpr h0
    have hl0 : ell (A 0) t w ≠ 0 := by
      intro e
      have := hl 0
      rw [e, zero_mul] at this
      exact mul_ne_zero hk hσ0 this
    have hσt : σ t * ell (A 0) t w = ell (A 1) t w := by
      apply mul_right_cancel₀ h0
      rw [mul_assoc, ← hl 0, ← hl 1, e1, map_mul]
      ring
    have hσw : σ w * ell (A 0) t w = ell (A 2) t w := by
      apply mul_right_cancel₀ h0
      rw [mul_assoc, ← hl 0, ← hl 2, e2, map_mul]
      ring
    have hq : ell (A 0) t w * ell (A 3) t w = ell (A 1) t w * ell (A 2) t w := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h0)
      have e := congrArg σ hquad
      rw [map_mul, map_mul] at e
      linear_combination (k ^ 2) * e - (r 0 * ell (A 3) t w) * hl 0 - (k * σ (r 0)) * hl 3 +
        (r 0 * ell (A 2) t w) * hl 1 + (k * σ (r 1)) * hl 2
    rcases ruling hβ hαγ hρ hρ0 hw hcurve R hR σ A hl0 hσt hσw hq with h | ⟨a, b, c, d, hP, h⟩
    · exact Or.inl h
    · right
      have hst : Transcendental ℂ (σ t) := fun halg ↦
        htt ((isAlgebraic_algHom_iff (σ : L →ₐ[ℂ] L) σ.injective).mp halg)
      exact adjoin_eq σ hst a b c d hP h
  have hcount := card_mobius_le w hw R hRnd h3 (fixing_le hβ hαγ hρ hρ0 hw hcurve hgen)
  have htwo := card_le_two_mul (G := L ≃ₐ[ℂ] L) (MobAct w hw R)
    (fun σ ↦ ℂ⟮σ t⟯ = ℂ⟮w⟯) dich (by
      intro g h hg hh
      have hρ' : ℂ⟮(h⁻¹ * g) t⟯ = ℂ⟮t⟯ := by
        rw [AlgEquiv.mul_apply, ← adjoin_map_equiv', hg, ← hh, adjoin_map_equiv',
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rcases dich (h⁻¹ * g) with hP | hS
      · exact hP
      · exfalso
        apply htnm
        rw [← hS, hρ']
        exact IntermediateField.mem_adjoin_simple_self ℂ t)
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ 2 * (3 * (images R).ncard) :=
        htwo.trans (Nat.mul_le_mul_left 2 hcount)
    _ ≤ 2 * (3 * stabCountF (s₁ :: s₂ :: s₃ :: rest)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 himg)

end

end Paper60.OpusBases.Genus4

#print axioms Paper60.OpusBases.Genus4.card_le_bicyclic_gen
