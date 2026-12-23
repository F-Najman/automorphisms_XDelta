import Paper60.OpusBases.Genus4.Bicyclic
import Paper60.OpusBases.Genus4.Cone7
import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # Automorphism bounds for genus-four function fields from canonical coordinates

Let `L` be a function field of genus four over `ℂ` with four independent functions `r` in `L(D)`,
`D ≥ 0`, `deg D = 6` (so `r` is a basis of a canonical system), nine independent products in
`L(2D)`, and one coordinate constant.

* `card_le_cone7`: if `r₀r₂ = r₁²` and `r₃³ + 5r₁²r₃ = r₁(7r₂² − r₀²)` (the model of Table 1,
  row 7), then `#Aut ≤ 8`.
* `card_le_bicyclic`: if `r₀r₃ = r₁r₂` and `r₃³ − αr₁³ + βr₂³ − βγr₀³ = 0` (the curve
  `t³(w³ − α) + β(w³ − γ) = 0`), and `(z³ − α)(z³ − γ)` is the image of a monic integer polynomial
  whose roots modulo a prime `p` are distinct, then `#Aut ≤ 2 · 3 · s`, where `s` is the Möbius
  stabilizer count modulo `p`. -/

namespace Paper60.OpusBases.Genus4

open TauCeti Polynomial Paper60.OpusBases.X54 Paper60.OpusFour.Mobius
open scoped IntermediateField

noncomputable section

variable {L : Type*} [Field L] [Algebra ℂ L]

local notation "ι" => algebraMap ℂ L

/-- `ℂ(x₁, x₂)` is everything once it contains all coordinates. -/
theorem eq_top_of_coords (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 6) (r : Fin 4 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (pairs : Fin 9 → Fin 4 × Fin 4)
    (hprod : LinearIndependent ℂ (fun a : Fin 9 ↦ r (pairs a).1 * r (pairs a).2))
    (K : IntermediateField ℂ L) (hK : ∀ i, r i ∈ K) : K = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections hL _ hprod (by simp)
    (add_nonneg hD0 hD0)
    (fun j => mul_mem_riemannRochSpace_add (hr (pairs j).1) (hr (pairs j).2))
  · norm_num [Divisor.degree_add, hD]
  · exact fun j => mul_mem (hK _) (hK _)

theorem not_alg_of_indep {r : Fin 4 → L} (hli : LinearIndependent ℂ r) {i : Fin 4} (hi : i ≠ 0)
    (x : L) (hx : r i = x * r 0) : Transcendental ℂ x := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  rintro ⟨c, hc⟩
  have hinj : Function.Injective ![(0 : Fin 4), i] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have h2 := hli.comp _ hinj
  have he : r ∘ ![(0 : Fin 4), i] = ![r 0, r i] := by
    funext k; fin_cases k <;> rfl
  rw [he, LinearIndependent.pair_iff] at h2
  have := (h2 (-c) 1 (by rw [hx, ← hc, Algebra.smul_def, one_smul, map_neg]; ring)).2
  exact one_ne_zero this

/-! ### Table 1, row 7 -/

set_option maxHeartbeats 1000000 in
/-- **At most eight automorphisms on the cone model of row 7.** -/
theorem card_le_cone7 [Finite (L ≃ₐ[ℂ] L)] (hL : IsFunctionField ℂ L)
    (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 4) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 6) (r : Fin 4 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ r) (pairs : Fin 9 → Fin 4 × Fin 4)
    (hprod : LinearIndependent ℂ (fun a : Fin 9 ↦ r (pairs a).1 * r (pairs a).2))
    (hcone : r 0 * r 2 = r 1 ^ 2)
    (hcub : r 3 ^ 3 + 5 * r 1 ^ 2 * r 3 - r 1 * (7 * r 2 ^ 2 - r 0 ^ 2) = 0)
    (hconst : ∃ i : Fin 4, ∃ c : ℂ, r i = ι c) :
    Nat.card (L ≃ₐ[ℂ] L) ≤ 8 := by
  have h0 : r 0 ≠ 0 := hli.ne_zero 0
  set t := r 1 / r 0 with htdef
  set y := r 3 / r 0 with hydef
  have e1 : r 1 = t * r 0 := by rw [htdef, div_mul_cancel₀ _ h0]
  have e3 : r 3 = y * r 0 := by rw [hydef, div_mul_cancel₀ _ h0]
  have e2 : r 2 = t ^ 2 * r 0 := by
    apply mul_left_cancel₀ h0
    rw [hcone, e1]; ring
  have ht : Transcendental ℂ t := not_alg_of_indep hli (by decide) t e1
  have hy : y ^ 3 + 5 * t ^ 2 * y - t * (7 * t ^ 4 - 1) = 0 := by
    rw [e1, e2, e3] at hcub
    have : (y ^ 3 + 5 * t ^ 2 * y - t * (7 * t ^ 4 - 1)) * r 0 ^ 3 = 0 := by
      linear_combination hcub
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 h0)
  -- generation
  have hmemt : t ∈ ℂ⟮t, y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hmemy : y ∈ ℂ⟮t, y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hr0 : r 0 ∈ ℂ⟮t, y⟯ := by
    obtain ⟨i, c, hc⟩ := hconst
    have hci : r i ≠ 0 := hli.ne_zero i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hc]; exact IntermediateField.algebraMap_mem _ c
    · have htn : t ≠ 0 := fun h ↦ hci (by rw [e1, h, zero_mul])
      rw [show r 0 = ι c / t by rw [← hc, e1, mul_div_cancel_left₀ _ htn]]
      exact div_mem (IntermediateField.algebraMap_mem _ c) hmemt
    · have htn : t ^ 2 ≠ 0 := fun h ↦ hci (by rw [e2, h, zero_mul])
      rw [show r 0 = ι c / t ^ 2 by rw [← hc, e2, mul_div_cancel_left₀ _ htn]]
      exact div_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hmemt 2)
    · have hyn : y ≠ 0 := fun h ↦ hci (by rw [e3, h, zero_mul])
      rw [show r 0 = ι c / y by rw [← hc, e3, mul_div_cancel_left₀ _ hyn]]
      exact div_mem (IntermediateField.algebraMap_mem _ c) hmemy
  have hgen : ℂ⟮t, y⟯ = ⊤ := by
    apply eq_top_of_coords hL hD0 hD r hr pairs hprod
    intro i
    fin_cases i
    · exact hr0
    · change r 1 ∈ _; rw [e1]; exact mul_mem hmemt hr0
    · change r 2 ∈ _; rw [e2]; exact mul_mem (pow_mem hmemt 2) hr0
    · change r 3 ∈ _; rw [e3]; exact mul_mem hmemy hr0
  apply card_le_eight ht hgen
  intro σ
  obtain ⟨A, k, hA, hk, hact⟩ := Row30.canonical_action_of_card_eq_genus hL hex
    (by simp [hg]) D (by rw [hD, hg]; norm_num) r hr hli σ
  have hl (i : Fin 4) : k * σ (r i) = lam7 A t y i * r 0 := by
    rw [← hact i, Fin.sum_univ_four, e1, e2, e3, lam7]
    simp only [rowPoly7, X81.quadPoly, map_add, map_mul, aeval_C, aeval_X, map_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Algebra.smul_def]
    ring
  have hσ0 : σ (r 0) ≠ 0 := (map_ne_zero σ).mpr h0
  have hl0 : lam7 A t y 0 ≠ 0 := by
    intro e
    have := hl 0
    rw [e, zero_mul] at this
    exact mul_ne_zero hk hσ0 this
  have hσt : σ t * lam7 A t y 0 = lam7 A t y 1 := by
    apply mul_right_cancel₀ h0
    rw [mul_assoc, ← hl 0, ← hl 1, e1, map_mul]
    ring
  have hσy : σ y * lam7 A t y 0 = lam7 A t y 3 := by
    apply mul_right_cancel₀ h0
    rw [mul_assoc, ← hl 0, ← hl 3, e3, map_mul]
    ring
  have hq : lam7 A t y 0 * lam7 A t y 2 = lam7 A t y 1 ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h0)
    have e := congrArg σ hcone
    rw [map_mul, map_pow] at e
    linear_combination (k ^ 2) * e - (r 0 * lam7 A t y 2) * hl 0 - (k * σ (r 0)) * hl 2 +
      (k * σ (r 1) + r 0 * lam7 A t y 1) * hl 1
  have hc : lam7 A t y 3 ^ 3 + 5 * lam7 A t y 1 ^ 2 * lam7 A t y 3 -
      lam7 A t y 1 * (7 * lam7 A t y 2 ^ 2 - lam7 A t y 0 ^ 2) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 h0)
    have e := congrArg σ hcub
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at e
    rw [zero_mul]
    have h3 : (k * σ (r 3)) ^ 3 + 5 * (k * σ (r 1)) ^ 2 * (k * σ (r 3)) -
        (k * σ (r 1)) * (7 * (k * σ (r 2)) ^ 2 - (k * σ (r 0)) ^ 2) = 0 := by
      linear_combination k ^ 3 * e
    rw [hl 0, hl 1, hl 2, hl 3] at h3
    linear_combination h3
  exact action7 ht hy σ A hA hl0 hσt hσy hq hc


/-! ### Curves `t³(w³ − α) + β(w³ − γ) = 0` on a smooth quadric -/

theorem adjoin_map_equiv' (f : L ≃ₐ[ℂ] L) (x : L) :
    (ℂ⟮x⟯).map (f : L →ₐ[ℂ] L) = ℂ⟮f x⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The bound `#Aut ≤ 2 · 3 · s` on a bicyclic model.** -/
theorem card_le_bicyclic [Finite (L ≃ₐ[ℂ] L)] (hL : IsFunctionField ℂ L)
    (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 4) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 6) (r : Fin 4 → L) (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ r) (pairs : Fin 9 → Fin 4 × Fin 4)
    (hprod : LinearIndependent ℂ (fun a : Fin 9 ↦ r (pairs a).1 * r (pairs a).2))
    {α β γ ρ : ℂ} (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    (hquad : r 0 * r 3 = r 1 * r 2)
    (hcub : r 3 ^ 3 - ι α * r 1 ^ 3 + ι β * r 2 ^ 3 - ι (β * γ) * r 0 ^ 3 = 0)
    (hconst : ∃ i : Fin 4, ∃ c : ℂ, r i = ι c)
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
  have hr0 : r 0 ∈ ℂ⟮w, t⟯ := by
    obtain ⟨i, c, hc⟩ := hconst
    have hci : r i ≠ 0 := hli.ne_zero i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hc]; exact IntermediateField.algebraMap_mem _ c
    · have hn : t ≠ 0 := fun h ↦ hci (by rw [e1, h, zero_mul])
      rw [show r 0 = ι c / t by rw [← hc, e1, mul_div_cancel_left₀ _ hn]]
      exact div_mem (IntermediateField.algebraMap_mem _ c) hmemt
    · have hn : w ≠ 0 := fun h ↦ hci (by rw [e2, h, zero_mul])
      rw [show r 0 = ι c / w by rw [← hc, e2, mul_div_cancel_left₀ _ hn]]
      exact div_mem (IntermediateField.algebraMap_mem _ c) hmemw
    · have hn : t * w ≠ 0 := fun h ↦ hci (by rw [e3, h, zero_mul])
      rw [show r 0 = ι c / (t * w) by rw [← hc, e3, mul_div_cancel_left₀ _ hn]]
      exact div_mem (IntermediateField.algebraMap_mem _ c) (mul_mem hmemt hmemw)
  have hgen : ℂ⟮w, t⟯ = ⊤ := by
    apply eq_top_of_coords hL hD0 hD r hr pairs hprod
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

#print axioms Paper60.OpusBases.Genus4.card_le_cone7
#print axioms Paper60.OpusBases.Genus4.card_le_bicyclic
