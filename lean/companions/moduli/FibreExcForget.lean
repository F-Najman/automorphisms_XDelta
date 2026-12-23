import FibreExcEquiv

/-!
# Forgetting from `H` to `H'` at the exceptional fibres

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item U2 of
`queue/HANDOFF.md`.

For `H ≤ H'` and fibre data `(β, π)` at level `H` and `(β', π')` at level `H'`
(`Exc1728Data`, `Exc0Data`, produced by `fibre_1728_core`, `fibre_0_core`): if `π v = ±H·Q`, then
the restriction of `v` to `F_{H'}` lies over the same `j` and
`π' (v|_{F_{H'}}) ∈ {±H'·Q, ±H'·β' Q}` (`j = 1728`), resp. `∈ {±H'·Q, ±H'·β' Q, ±H'·β'² Q}`
(`j = 0`); that is, the classifications are compatible with forgetting modulo the automorphisms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
  SemilinearAut

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq val_one_nsmul)

local notation "ℚbar" => AlgebraicClosure ℚ

section Sep

variable {W : WeierstrassCurve ℚbar} [DecidableEq ℚbar] (M : ℕ) [NeZero M]
  (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- Separation by `∏ (T - x²)` modulo an automorphism `β` with `x ∘ β = -x`. -/
theorem sep_two (hM2 : 2 ≤ M) (β : W.toAffine.Point ≃+ W.toAffine.Point)
    (hβx : ∀ P, xc (β P) = -xc P) {Q Q' : W.toAffine.Point} (hQ : addOrderOf Q = M)
    (hQ' : addOrderOf Q' = M) (h : powMarkPoly M H 2 Q = powMarkPoly M H 2 Q') :
    orb H Q' = orb H Q ∨ orb H Q' = orb H (β Q) := by
  have hG : ∀ (P : W.toAffine.Point) (z : ℚbar), z ^ 2 = xc P ^ 2 →
      ∃ γ ∈ ({AddEquiv.refl _, β} : Set (W.toAffine.Point ≃+ W.toAffine.Point)),
        xc (γ P) = z := by
    intro P z hz
    have h0 : (z - xc P) * (z + xc P) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact ⟨AddEquiv.refl _, Or.inl rfl, by
        rw [AddEquiv.refl_apply]
        linear_combination -h0⟩
    · exact ⟨β, Or.inr rfl, by
        rw [hβx]
        linear_combination -h0⟩
  obtain ⟨γ, hγ, hmem⟩ := exists_mem_orb_of_powMarkPoly_eq M H hM2 2 _ hG hQ hQ' h
  have hγQ : M • γ Q = 0 := by rw [← map_nsmul, nsmul_of_addOrderOf_eq hQ, map_zero]
  have := orb_eq_of_mem H hγQ hmem
  rcases hγ with rfl | rfl
  · exact Or.inl this
  · exact Or.inr this

open scoped Classical in
/-- Separation by `∏ (T - x³)` modulo an automorphism `β` with `x ∘ β = q x`, `q` a primitive
cube root of unity. -/
theorem sep_three (hM2 : 2 ≤ M) (β : W.toAffine.Point ≃+ W.toAffine.Point) {q : ℚbar}
    (hq3 : q ^ 3 = 1) (hqq : q ^ 2 + q + 1 = 0) (hβx : ∀ P, xc (β P) = q * xc P)
    {Q Q' : W.toAffine.Point} (hQ : addOrderOf Q = M) (hQ' : addOrderOf Q' = M)
    (h : powMarkPoly M H 3 Q = powMarkPoly M H 3 Q') :
    orb H Q' = orb H Q ∨ orb H Q' = orb H (β Q) ∨ orb H Q' = orb H (β (β Q)) := by
  have hG : ∀ (P : W.toAffine.Point) (z : ℚbar), z ^ 3 = xc P ^ 3 →
      ∃ γ ∈ ({AddEquiv.refl _, β, β.trans β} : Set (W.toAffine.Point ≃+ W.toAffine.Point)),
        xc (γ P) = z := by
    intro P z hz
    have h0 : (z - xc P) * (z - q * xc P) * (z - q ^ 2 * xc P) = 0 := by
      linear_combination hz - xc P * z ^ 2 * hqq + xc P ^ 2 * z * q * hqq - xc P ^ 3 * hq3
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact ⟨AddEquiv.refl _, Or.inl rfl, by
          rw [AddEquiv.refl_apply]
          linear_combination -h0⟩
      · exact ⟨β, Or.inr (Or.inl rfl), by
          rw [hβx]
          linear_combination -h0⟩
    · exact ⟨β.trans β, Or.inr (Or.inr rfl), by
        rw [AddEquiv.trans_apply, hβx, hβx]
        linear_combination -h0⟩
  obtain ⟨γ, hγ, hmem⟩ := exists_mem_orb_of_powMarkPoly_eq M H hM2 3 _ hG hQ hQ' h
  have hγQ : M • γ Q = 0 := by rw [← map_nsmul, nsmul_of_addOrderOf_eq hQ, map_zero]
  have := orb_eq_of_mem H hγQ hmem
  rcases hγ with rfl | rfl | rfl
  · exact Or.inl this
  · exact Or.inr (Or.inl this)
  · exact Or.inr (Or.inr this)

theorem mem_orb_mono {A : Type*} [AddCommGroup A] {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H')
    {P Q : A} (h : P ∈ orb H Q) : P ∈ orb H' Q := by
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, sup_le_sup_right hHH' _ hu, hu'⟩

theorem mem_orb_map {A : Type*} [AddCommGroup A] (γ : A ≃+ A) {P Q : A} (h : P ∈ orb H Q) :
    γ P ∈ orb H (γ Q) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu, map_nsmul γ _ _⟩

end Sep

variable (M : ℕ) [NeZero M] (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
include κ in
/-- **U2 at `j = 1728`.** -/
theorem forget_1728_of (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H')
    (β : (Eex1728.baseChange ℚbar).toAffine.Point ≃+ (Eex1728.baseChange ℚbar).toAffine.Point)
    (π : PlaceOver M H 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H)
    (h : Exc1728Data M H κ hM2 β π)
    (β' : (Eex1728.baseChange ℚbar).toAffine.Point ≃+ (Eex1728.baseChange ℚbar).toAffine.Point)
    (π' : PlaceOver M H' 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H')
    (h' : Exc1728Data M H' κ hM2 β' π')
    (v : PlaceOver M H 1728) (Q : (Eex1728.baseChange ℚbar).toAffine.Point)
    (hQ : addOrderOf Q = M) (hvQ : (π v).1 = orb H Q) :
    ∃ hv' : IsOver M H' 1728
        (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH')),
      (π' ⟨_, hv'⟩).1 = orb H' Q ∨ (π' ⟨_, hv'⟩).1 = orb H' (β' Q) := by
  obtain ⟨-, -, -, -, -, hspec⟩ := h
  obtain ⟨⟨i, hi, hβc⟩, -, -, -, -, hspec'⟩ := h'
  obtain ⟨Q₀, hQ₀, hπ₀, -, -, hfor⟩ := hspec v
  obtain ⟨hv', hsp⟩ := hfor H' hHH'
  refine ⟨hv', ?_⟩
  obtain ⟨Q₁, hQ₁, hπ₁, -, hsp₁, -⟩ := hspec' ⟨_, hv'⟩
  have hQ₀Q : orb H Q₀ = orb H Q := by rw [← hvQ, hπ₀]
  have hQ₀mem : Q₀ ∈ orb H' Q :=
    mem_orb_mono M hHH' (hQ₀Q ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀))
  have hQtors := nsmul_of_addOrderOf_eq hQ
  have hpoly : powMarkPoly M H' 2 Q₀ = powMarkPoly M H' 2 Q₁ := by
    ext n
    rw [← (hsp n).2]
    have := (hsp₁ 1 n).2
    rw [Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ₁)] at this
    exact this
  have hβx : ∀ P, xc (β' P) = -xc P := by
    intro P
    cases P with
    | zero =>
      have h0 : β' Point.zero = 0 := map_zero β'
      rw [h0]
      show (0 : ℚbar) = -0
      rw [neg_zero]
    | some x y hxy =>
      obtain ⟨h', e⟩ := hβc x y hxy
      rw [e, xc_some, xc_some]
  have horb₁ : (π' ⟨_, hv'⟩).1 = orb H' Q₁ := congrArg Subtype.val hπ₁
  have hβQtors : M • β' Q = 0 := by rw [← map_nsmul, hQtors, map_zero]
  rcases sep_two M H' hM2 β' hβx hQ₀ hQ₁ hpoly with h1 | h1
  · left
    rw [horb₁, h1]
    exact orb_eq_of_mem H' hQtors hQ₀mem
  · right
    rw [horb₁, h1]
    exact orb_eq_of_mem H' hβQtors (mem_orb_map M H' β' hQ₀mem)

open scoped Classical in
include κ in
/-- **U2 at `j = 0`.** -/
theorem forget_0_of (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H')
    (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
    (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H)
    (h : Exc0Data M H κ hM2 β π)
    (β' : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
    (π' : PlaceOver M H' 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H')
    (h' : Exc0Data M H' κ hM2 β' π')
    (v : PlaceOver M H 0) (Q : (Eex0.baseChange ℚbar).toAffine.Point)
    (hQ : addOrderOf Q = M) (hvQ : (π v).1 = orb H Q) :
    ∃ hv' : IsOver M H' 0
        (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH')),
      (π' ⟨_, hv'⟩).1 = orb H' Q ∨ (π' ⟨_, hv'⟩).1 = orb H' (β' Q) ∨
        (π' ⟨_, hv'⟩).1 = orb H' (β' (β' Q)) := by
  obtain ⟨-, -, -, -, -, hspec⟩ := h
  obtain ⟨⟨q, hq3, hq1, hβc⟩, -, -, -, -, hspec'⟩ := h'
  have hqq : q ^ 2 + q + 1 = 0 := by
    have h : (q - 1) * (q ^ 2 + q + 1) = 0 := by linear_combination hq3
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hq1)
  obtain ⟨Q₀, hQ₀, hπ₀, -, -, hfor⟩ := hspec v
  obtain ⟨hv', hsp⟩ := hfor H' hHH'
  refine ⟨hv', ?_⟩
  obtain ⟨Q₁, hQ₁, hπ₁, -, hsp₁, -⟩ := hspec' ⟨_, hv'⟩
  have hQ₀Q : orb H Q₀ = orb H Q := by rw [← hvQ, hπ₀]
  have hQ₀mem : Q₀ ∈ orb H' Q :=
    mem_orb_mono M hHH' (hQ₀Q ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀))
  have hQtors := nsmul_of_addOrderOf_eq hQ
  have hpoly : powMarkPoly M H' 3 Q₀ = powMarkPoly M H' 3 Q₁ := by
    ext n
    rw [← (hsp n).2]
    have := (hsp₁ 1 n).2
    rw [Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ₁)] at this
    exact this
  have hβx : ∀ P, xc (β' P) = q * xc P := by
    intro P
    cases P with
    | zero =>
      have h0 : β' Point.zero = 0 := map_zero β'
      rw [h0]
      show (0 : ℚbar) = q * 0
      rw [mul_zero]
    | some x y hxy =>
      obtain ⟨h', e⟩ := hβc x y hxy
      rw [e, xc_some, xc_some]
  have horb₁ : (π' ⟨_, hv'⟩).1 = orb H' Q₁ := congrArg Subtype.val hπ₁
  have hβQtors : M • β' Q = 0 := by rw [← map_nsmul, hQtors, map_zero]
  have hββQtors : M • β' (β' Q) = 0 := by rw [← map_nsmul, hβQtors, map_zero]
  rcases sep_three M H' hM2 β' hq3 hqq hβx hQ₀ hQ₁ hpoly with h1 | h1 | h1
  · left
    rw [horb₁, h1]
    exact orb_eq_of_mem H' hQtors hQ₀mem
  · right; left
    rw [horb₁, h1]
    exact orb_eq_of_mem H' hβQtors (mem_orb_map M H' β' hQ₀mem)
  · right; right
    rw [horb₁, h1]
    exact orb_eq_of_mem H' hββQtors (mem_orb_map M H' β' (mem_orb_map M H' β' hQ₀mem))

open scoped Classical in
include κ in
/-- **U2 at the exceptional fibres**, for the fibre data of `fibre_1728_core`/`fibre_0_core`. -/
theorem forget_exceptional (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H') :
    (∃ (β β' : (Eex1728.baseChange ℚbar).toAffine.Point ≃+
          (Eex1728.baseChange ℚbar).toAffine.Point)
        (π : PlaceOver M H 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H)
        (π' : PlaceOver M H' 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H'),
      Exc1728Data M H κ hM2 β π ∧ Exc1728Data M H' κ hM2 β' π' ∧
      ∀ (v : PlaceOver M H 1728) (Q : (Eex1728.baseChange ℚbar).toAffine.Point),
        addOrderOf Q = M → (π v).1 = orb H Q →
        ∃ hv' : IsOver M H' 1728
            (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH')),
          (π' ⟨_, hv'⟩).1 = orb H' Q ∨ (π' ⟨_, hv'⟩).1 = orb H' (β' Q)) ∧
    ∃ (β β' : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
        (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H)
        (π' : PlaceOver M H' 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H'),
      Exc0Data M H κ hM2 β π ∧ Exc0Data M H' κ hM2 β' π' ∧
      ∀ (v : PlaceOver M H 0) (Q : (Eex0.baseChange ℚbar).toAffine.Point),
        addOrderOf Q = M → (π v).1 = orb H Q →
        ∃ hv' : IsOver M H' 0
            (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH')),
          (π' ⟨_, hv'⟩).1 = orb H' Q ∨ (π' ⟨_, hv'⟩).1 = orb H' (β' Q) ∨
            (π' ⟨_, hv'⟩).1 = orb H' (β' (β' Q)) := by
  obtain ⟨β, π, h⟩ := fibre_1728_core M H κ hM2
  obtain ⟨β', π', h'⟩ := fibre_1728_core M H' κ hM2
  obtain ⟨γ, ρ, g⟩ := fibre_0_core M H κ hM2
  obtain ⟨γ', ρ', g'⟩ := fibre_0_core M H' κ hM2
  exact ⟨⟨β, β', π, π', h, h', fun v Q hQ hvQ => forget_1728_of M κ hM2 hHH' β π h β' π' h' v Q hQ hvQ⟩,
    γ, γ', ρ, ρ', g, g', fun v Q hQ hvQ => forget_0_of M κ hM2 hHH' γ ρ g γ' ρ' g' v Q hQ hvQ⟩

end Paper60.Descent

#print axioms Paper60.Descent.forget_1728_of
#print axioms Paper60.Descent.forget_0_of
#print axioms Paper60.Descent.forget_exceptional
