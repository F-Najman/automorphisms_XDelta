import Paper60.OpusBases.X38.Bidegree

/-! # Bidegree-`(3, 3)` curves whose rulings cannot be exchanged

A variant of `X38.Bidegree.card_le`. Let `F(u, w) = Σ φᵢⱼ uⁱwʲ = 0` be the curve and let
`R`, `R'` be the branch points of the two rulings: the roots of `D(T) = disc_W F(T, W)` and of
`D'(T) = disc_U F(U, T)` (the discriminant `discT` of the transposed matrix), both of degree twelve.

If an automorphism `σ` exchanged the rulings (`Exch`: `σ(u)` a Möbius function of `w`), then so
would `σ⁻¹` (a ruling-preserving `σ⁻¹` would make `u` a Möbius function of `w`), hence `σ(w)` is a
Möbius function `M(u)` of `u`. Applying `σ` to `F(u, w) = 0` gives a relation of bidegree `(3, 3)`
which by `Complete33` is a multiple of `F`: `Fᵀ(M(T), m(W)) ∼ F(T, W)` (`transform_exch`). By the
covariance of discriminants (`root_of_transform₂`, `Genus4.root_of_transform` with two matrices),
`M` maps `R` into `R'`. So if no Möbius map carries `R` into `R'` (`hno`), every automorphism
preserves the rulings and `#Aut ≤ #(Möbius permutations of R)` (`card_le_noswap`): the factor two of
`X38.Bidegree.card_le` disappears. -/

namespace Paper60.OpusBases.T1R3.NoSwap

open TauCeti Polynomial Paper60.OpusBases.X54 Paper60.OpusBases.Genus4 Paper60.OpusFour.Mobius
open Paper60.OpusBases.X38.Bidegree
open scoped IntermediateField

noncomputable section

/-- **`Genus4.root_of_transform` with two matrices**: if `ψ(M(T), m(W))` is a multiple of
`φ(T, W)`, the Möbius map `M` maps the roots of `discT φ` to roots of `discT ψ`. -/
theorem root_of_transform₂ (φ ψ : Fin 4 → Fin 4 → ℂ) (a' b' c' d' a b c d lam : ℂ)
    (hdet' : a' * d' - b' * c' ≠ 0) (hdet : a * d - b * c ≠ 0)
    (hlead : disc3 (ψ 3 3) (ψ 3 2) (ψ 3 1) (ψ 3 0) ≠ 0)
    (htr : ∀ T W, transF ψ a' b' c' d' a b c d T W = lam * evalF φ T W)
    (z : ℂ) (hz : discT φ z = 0) :
    c' * z + d' ≠ 0 ∧ discT ψ ((a' * z + b') / (c' * z + d')) = 0 := by
  set e : Fin 4 → ℂ := fun j ↦ coeffWh ψ j (a' * z + b') (c' * z + d') with he
  have hW : ∀ W, (mobC (e 3) (e 2) (e 1) (e 0) a b c d).1 * W ^ 3 +
      (mobC (e 3) (e 2) (e 1) (e 0) a b c d).2.1 * W ^ 2 +
      (mobC (e 3) (e 2) (e 1) (e 0) a b c d).2.2.1 * W +
      (mobC (e 3) (e 2) (e 1) (e 0) a b c d).2.2.2 =
      (lam * coeffW φ 3 z) * W ^ 3 + (lam * coeffW φ 2 z) * W ^ 2 + (lam * coeffW φ 1 z) * W +
        lam * coeffW φ 0 z := by
    intro W
    rw [mobC_eval]
    have := htr z W
    simp only [transF, evalF] at this
    simp only [he]
    linear_combination this
  obtain ⟨k3, k2, k1, k0⟩ := cubic_coeffs_eq hW
  have hd : (a * d - b * c) ^ 6 * disc3 (e 3) (e 2) (e 1) (e 0) = 0 := by
    rw [← disc3_mob, k3, k2, k1, k0, disc3_smul]
    simp only [discT] at hz
    rw [hz, mul_zero]
  have he0 : disc3 (e 3) (e 2) (e 1) (e 0) = 0 :=
    (mul_eq_zero.mp hd).resolve_left (pow_ne_zero 6 hdet)
  have hcd : c' * z + d' ≠ 0 := by
    intro h0
    have hab : a' * z + b' ≠ 0 := by
      intro h1
      exact hdet' (by linear_combination a' * h0 - c' * h1)
    have : disc3 (e 3) (e 2) (e 1) (e 0) =
        (a' * z + b') ^ 12 * disc3 (ψ 3 3) (ψ 3 2) (ψ 3 1) (ψ 3 0) := by
      simp only [he, coeffWh, h0, disc3]
      ring
    rw [this] at he0
    exact (mul_ne_zero (pow_ne_zero 12 hab) hlead) he0
  refine ⟨hcd, ?_⟩
  have : disc3 (e 3) (e 2) (e 1) (e 0) =
      (c' * z + d') ^ 12 * discT ψ ((a' * z + b') / (c' * z + d')) := by
    simp only [he, coeffWh, discT, coeffW, disc3]
    field_simp
  rw [this] at he0
  exact (mul_eq_zero.mp he0).resolve_left (pow_ne_zero 12 hcd)

section field

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

variable {u w : F}

/-- **An automorphism exchanging the rulings transforms `F` into a multiple of `Fᵀ`.** -/
theorem transform_exch (φ : Fin 4 → Fin 4 → ℂ) (hcurve : ev33 (fun i j ↦ ι (φ i j)) u w = 0)
    (h33 : Complete33 φ u w) (σ : F ≃ₐ[ℂ] F) {a b c d a' b' c' d' : ℂ}
    (hm : σ u * (ι c * w + ι d) = ι a * w + ι b)
    (hm' : σ w * (ι c' * u + ι d') = ι a' * u + ι b') :
    ∃ lam : ℂ, ∀ T W : ℂ,
      transF (fun i j ↦ φ j i) a' b' c' d' a b c d T W = lam * evalF φ T W := by
  have hσ := congrArg σ hcurve
  simp only [ev33, map_add, map_mul, map_pow, AlgEquiv.commutes, map_zero] at hσ
  have key : tr33 (fun i j ↦ ι (φ j i)) (ι a') (ι b') (ι c') (ι d') (ι a) (ι b) (ι c) (ι d)
      u w = 0 := by
    simp only [tr33]
    rw [← hm, ← hm']
    linear_combination ((ι c' * u + ι d') ^ 3 * (ι c * w + ι d) ^ 3) * hσ
  obtain ⟨lam, hlam⟩ := h33 (trans (fun i j ↦ φ j i) (sym3 a' b' c' d') (sym3 a b c d)) (by
    have e : (fun i j ↦ ι (trans (fun i j ↦ φ j i) (sym3 a' b' c' d') (sym3 a b c d) i j)) =
        trans (fun i j ↦ ι (φ j i)) (sym3 (ι a') (ι b') (ι c') (ι d'))
          (sym3 (ι a) (ι b) (ι c) (ι d)) := by
      funext i j
      rw [map_trans]
      simp only [map_sym3]
    rw [e, ev33_trans]
    exact key)
  refine ⟨lam, fun T W ↦ ?_⟩
  rw [← tr33_eq_transF, ← ev33_trans, ev33_eq_evalF]
  exact hlam T W

/-- A linear relation `α u + β = 0` with `u` not constant is trivial. -/
theorem lin_zero (h22 : Indep22 u w) {α β : ℂ} (h : ι α * u + ι β = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨z00, -, -, z10, -⟩ := h22 β 0 0 α 0 0 0 0 0 (by
    simp only [map_zero]
    linear_combination h)
  exact ⟨z10, z00⟩

/-- **No exchanging automorphism**: if `σ` exchanges the rulings, then (as `σ⁻¹` does too)
`σ(w) = M(u)` and `M` maps the branch points of the first ruling into those of the second. -/
theorem not_exch (hu : Transcendental ℂ u) (hw : Transcendental ℂ w) (h22 : Indep22 u w)
    (φ : Fin 4 → Fin 4 → ℂ) (hcurve : ev33 (fun i j ↦ ι (φ i j)) u w = 0)
    (h33 : Complete33 φ u w) (hleadT : disc3 (φ 3 3) (φ 2 3) (φ 1 3) (φ 0 3) ≠ 0)
    (R R' : List ℂ) (hR : ∀ z, discT φ z = 0 ↔ z ∈ R)
    (hR' : ∀ z, discT (fun i j ↦ φ j i) z = 0 ↔ z ∈ R')
    (hno : ∀ a b c d : ℂ, a * d - b * c ≠ 0 → (∀ z ∈ R, c * z + d ≠ 0) →
      (∀ z ∈ R, mob a b c d z ∈ R') → False)
    (σ : F ≃ₐ[ℂ] F) (hdinv : Exch u w σ⁻¹ ∨ Pres u w σ⁻¹) : ¬ Exch u w σ := by
  rintro ⟨a, b, c, d, hP, hm⟩
  have hdet := det_ne_of_not_const (fun e ↦ not_const hu σ e) a b c d hP hm
  have hsσ (x : F) : σ (σ⁻¹ x) = x := by
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rcases hdinv with ⟨a₂, b₂, c₂, d₂, hP₂, hm₂⟩ | ⟨-, -, -, -, a₂, b₂, c₂, d₂, -, -, hP₂, hm₂⟩
  · -- `σ⁻¹` exchanges: `σ w` is a Möbius function of `u`
    have h1 := congrArg σ hm₂
    simp only [map_mul, map_add, AlgEquiv.commutes, hsσ] at h1
    have hσw : σ w * (ι c₂ * u + ι (-a₂)) = ι (-d₂) * u + ι b₂ := by
      simp only [map_neg]
      linear_combination h1
    have hP' : ι c₂ * u + ι (-a₂) ≠ 0 := by
      intro h0
      obtain ⟨hc₂, ha₂⟩ := lin_zero h22 h0
      have h2 : ι (-d₂) * u + ι b₂ = 0 := by rw [← hσw, h0, mul_zero]
      obtain ⟨hd₂, hb₂⟩ := lin_zero h22 h2
      apply hP₂
      rw [hc₂, neg_eq_zero.mp hd₂]
      simp
    have hdet' := det_ne_of_not_const (fun e ↦ not_const hw σ e) _ _ _ _ hP' hσw
    obtain ⟨lam, htr⟩ := transform_exch φ hcurve h33 σ hm hσw
    apply hno (-d₂) b₂ c₂ (-a₂) hdet'
    · intro z hz
      exact (root_of_transform₂ φ (fun i j ↦ φ j i) _ _ _ _ a b c d lam hdet' hdet hleadT htr z
        ((hR z).mpr hz)).1
    · intro z hz
      exact (hR' _).mp (root_of_transform₂ φ (fun i j ↦ φ j i) _ _ _ _ a b c d lam hdet' hdet
        hleadT htr z ((hR z).mpr hz)).2
  · -- `σ⁻¹` preserves: then `u` would be a Möbius function of `w`
    have h1 := congrArg σ hm₂
    simp only [map_mul, map_add, AlgEquiv.commutes, hsσ] at h1
    obtain ⟨z00, z01, -, z10, z11, -⟩ := h22 (a₂ * b + b₂ * d) (a₂ * a + b₂ * c) 0
      (-(c₂ * b + d₂ * d)) (-(c₂ * a + d₂ * c)) 0 0 0 0 (by
        simp only [map_add, map_mul, map_neg, map_zero]
        linear_combination (-(ι c * w + ι d)) * h1 - (ι a₂ - ι c₂ * u) * hm)
    have hc₂ : c₂ = 0 := by
      have : c₂ * (a * d - b * c) = 0 := by
        linear_combination (-d) * z11 + c * z10
      exact (mul_eq_zero.mp this).resolve_right hdet
    have hd₂ : d₂ = 0 := by
      have : d₂ * (a * d - b * c) = 0 := by
        linear_combination (-a) * z10 + b * z11
      exact (mul_eq_zero.mp this).resolve_right hdet
    apply hP₂
    rw [hc₂, hd₂]
    simp

end field

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- **`#Aut ≤ #(Möbius permutations of the branch points)` when no Möbius map carries the branch
points of the first ruling into those of the second.** -/
theorem card_le_noswap [Finite (L ≃ₐ[ℂ] L)] (hL : IsFunctionField ℂ L)
    (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 4) {D : Divisor ℂ L}
    (hD : Divisor.degree D = 6) (Y : Fin 4 → L) (hY : ∀ i, Y i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ Y) (hquad : Y 0 * Y 3 = Y 1 * Y 2) (u w : L)
    (e1 : Y 1 = u * Y 0) (e2 : Y 2 = w * Y 0) (htop : ℂ⟮u, w⟯ = ⊤) (h22 : Indep22 u w)
    (φ : Fin 4 → Fin 4 → ℂ) (hcurve : ev33 (fun i j ↦ algebraMap ℂ L (φ i j)) u w = 0)
    (h33 : Complete33 φ u w) (hlead : disc3 (φ 3 3) (φ 3 2) (φ 3 1) (φ 3 0) ≠ 0)
    (hleadT : disc3 (φ 3 3) (φ 2 3) (φ 1 3) (φ 0 3) ≠ 0)
    (hker : ∀ v0 v1 v2 v3 : ℂ, φ 0 0 * v0 + φ 0 1 * v1 + φ 0 2 * v2 + φ 0 3 * v3 = 0 →
      φ 1 0 * v0 + φ 1 1 * v1 + φ 1 2 * v2 + φ 1 3 * v3 = 0 →
      φ 2 0 * v0 + φ 2 1 * v1 + φ 2 2 * v2 + φ 2 3 * v3 = 0 →
      φ 3 0 * v0 + φ 3 1 * v1 + φ 3 2 * v2 + φ 3 3 * v3 = 0 →
      v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0)
    (R : List ℂ) (hRnd : R.Nodup) (h3 : 3 ≤ R.length) (hR : ∀ z, discT φ z = 0 ↔ z ∈ R)
    (R' : List ℂ) (hR' : ∀ z, discT (fun i j ↦ φ j i) z = 0 ↔ z ∈ R')
    (hno : ∀ a b c d : ℂ, a * d - b * c ≠ 0 → (∀ z ∈ R, c * z + d ≠ 0) →
      (∀ z ∈ R, mob a b c d z ∈ R') → False) :
    Nat.card (L ≃ₐ[ℂ] L) ≤ (images R).ncard := by
  have h0 : Y 0 ≠ 0 := hli.ne_zero 0
  have e3 : Y 3 = u * w * Y 0 := by
    apply mul_left_cancel₀ h0
    rw [hquad, e1, e2]; ring
  have hu : Transcendental ℂ u := not_alg_of_indep hli (by decide) u e1
  have hw : Transcendental ℂ w := not_alg_of_indep hli (by decide) w e2
  -- every automorphism exchanges or preserves the rulings (as in `X38.Bidegree.card_le`)
  have dich (σ : L ≃ₐ[ℂ] L) : Exch u w σ ∨ Pres u w σ := by
    obtain ⟨A, k, -, hk, hact⟩ := Row30.canonical_action_of_card_eq_genus hL hex
      (by simp [hg]) D (by rw [hD, hg]; norm_num) Y hY hli σ
    have hl (i : Fin 4) : k * σ (Y i) = ell (A i) u w * Y 0 := by
      rw [← hact i, Fin.sum_univ_four, e1, e2, e3, ell]
      simp only [Algebra.smul_def]
      ring
    have hσ0 : σ (Y 0) ≠ 0 := (map_ne_zero σ).mpr h0
    have hl0 : ell (A 0) u w ≠ 0 := by
      intro e
      have := hl 0
      rw [e, zero_mul] at this
      exact mul_ne_zero hk hσ0 this
    have hσt : σ u * ell (A 0) u w = ell (A 1) u w := by
      apply mul_right_cancel₀ h0
      rw [mul_assoc, ← hl 0, ← hl 1, e1, map_mul]
      ring
    have hσw : σ w * ell (A 0) u w = ell (A 2) u w := by
      apply mul_right_cancel₀ h0
      rw [mul_assoc, ← hl 0, ← hl 2, e2, map_mul]
      ring
    have hq : ell (A 0) u w * ell (A 3) u w = ell (A 1) u w * ell (A 2) u w := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h0)
      have e := congrArg σ hquad
      rw [map_mul, map_mul] at e
      linear_combination (k ^ 2) * e - (Y 0 * ell (A 3) u w) * hl 0 - (k * σ (Y 0)) * hl 3 +
        (Y 0 * ell (A 2) u w) * hl 1 + (k * σ (Y 1)) * hl 2
    exact segre22 hw h22 σ A hl0 hσt hσw hq
  -- no automorphism exchanges the rulings
  have hpres (σ : L ≃ₐ[ℂ] L) : MobAct u hu R σ := by
    rcases dich σ with hE | hP
    · exact absurd hE (not_exch hu hw h22 φ hcurve h33 hleadT R R' hR hR' hno σ (dich σ⁻¹))
    · exact mobAct_of_pres hu hw φ hcurve h33 hlead R hR σ hP
  have hinj : ∀ σ τ : L ≃ₐ[ℂ] L, σ u = τ u → σ = τ := by
    intro σ τ h
    have h1 : τ⁻¹ * σ = 1 := eq_one_of_fix hw h22 φ hcurve h33 hker htop _ (dich _) (by
      rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    exact (inv_mul_eq_one.mp h1).symm
  have hcount := card_mobAct_le hu R hRnd h3 hinj
  have heq : Nat.card {σ : L ≃ₐ[ℂ] L // MobAct u hu R σ} = Nat.card (L ≃ₐ[ℂ] L) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv hpres)
  rw [← heq]
  exact hcount

end

end Paper60.OpusBases.T1R3.NoSwap

#print axioms Paper60.OpusBases.T1R3.NoSwap.root_of_transform₂
#print axioms Paper60.OpusBases.T1R3.NoSwap.not_exch
#print axioms Paper60.OpusBases.T1R3.NoSwap.card_le_noswap
