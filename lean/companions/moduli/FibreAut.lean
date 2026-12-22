import FibreExceptional

/-!
# Automorphisms of the chosen models

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); the "next lemma" of the
finite-fibre note (passage from markings modulo `G_a` to isomorphism classes of pairs).

A variable change `C` with `C • E = E` acts on points by
`(x, y) ↦ (u⁻²(x - r), u⁻³(y - t - s(x - r)))` (`exists_vc_pointEquiv`). For the chosen models:

* `aut_ordinary` (`E = ofJ a`, `a ≠ 0, 1728`): the induced map is `1` or `-1`;
* `aut_1728` (`E^ex_1728 : y² = x³ - 36x`): it is `±1` or `(x, y) ↦ (-x, i y)` with `i² = -1`;
* `aut_0` (`E^ex_0 : y² = x³ - 2·1728⁴`): it is `(x, y) ↦ (ζ x, η y)` with `ζ³ = 1`, `η² = 1`.

So every automorphism of `E_a` induced by a variable change acts on markings through `G_a`
(`-1` acts trivially, `markingMap_neg`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ

section General

variable {F : Type*} [Field F]

theorem vc_u_pow_of_c₄ {W : WeierstrassCurve F} (C : VariableChange F) (h : C • W = W)
    (hc₄ : W.c₄ ≠ 0) : ((C.u⁻¹ : Fˣ) : F) ^ 4 = 1 := by
  have := congrArg WeierstrassCurve.c₄ h
  rw [variableChange_c₄] at this
  have h0 : (((C.u⁻¹ : Fˣ) : F) ^ 4 - 1) * W.c₄ = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hc₄)

theorem vc_u_pow_of_c₆ {W : WeierstrassCurve F} (C : VariableChange F) (h : C • W = W)
    (hc₆ : W.c₆ ≠ 0) : ((C.u⁻¹ : Fˣ) : F) ^ 6 = 1 := by
  have := congrArg WeierstrassCurve.c₆ h
  rw [variableChange_c₆] at this
  have h0 : (((C.u⁻¹ : Fˣ) : F) ^ 6 - 1) * W.c₆ = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hc₆)

theorem vc_u_ne_zero (C : VariableChange F) : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _

/-- For a short model (`a₁ = a₂ = a₃ = 0`) in characteristic `≠ 2, 3`, an automorphism has
`r = s = t = 0`. -/
theorem vc_rst_of_short [CharZero F] {W : WeierstrassCurve F} (C : VariableChange F)
    (h : C • W = W) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    C.s = 0 ∧ C.r = 0 ∧ C.t = 0 := by
  have hv := vc_u_ne_zero C
  have e1 := congrArg WeierstrassCurve.a₁ h
  have e2 := congrArg WeierstrassCurve.a₂ h
  have e3 := congrArg WeierstrassCurve.a₃ h
  rw [variableChange_a₁, h1] at e1
  rw [variableChange_a₂, h1, h2] at e2
  rw [variableChange_a₃, h1, h3] at e3
  have hs : C.s = 0 := by
    have : (2 : F) * C.s = 0 := by
      have := (mul_eq_zero.1 (show ((C.u⁻¹ : Fˣ) : F) * (0 + 2 * C.s) = 0 from e1)).resolve_left hv
      linear_combination this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hr : C.r = 0 := by
    rw [hs] at e2
    have := (mul_eq_zero.1 (show ((C.u⁻¹ : Fˣ) : F) ^ 2 * (0 - 0 * 0 + 3 * C.r - 0 ^ 2) = 0
      from e2)).resolve_left (pow_ne_zero _ hv)
    have h3r : (3 : F) * C.r = 0 := by linear_combination this
    exact (mul_eq_zero.1 h3r).resolve_left three_ne_zero
  have ht : C.t = 0 := by
    rw [hr] at e3
    have := (mul_eq_zero.1 (show ((C.u⁻¹ : Fˣ) : F) ^ 3 * (0 + 0 * 0 + 2 * C.t) = 0
      from e3)).resolve_left (pow_ne_zero _ hv)
    have h2t : (2 : F) * C.t = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2t).resolve_left two_ne_zero
  exact ⟨hs, hr, ht⟩

end General

open scoped Classical in
/-- **Automorphisms of `ofJ a`, `a ≠ 0, 1728`**: `±1`. -/
theorem aut_ordinary {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) (C : VariableChange ℚbar)
    (hC : C • (fibreCurve a).baseChange ℚbar = (fibreCurve a).baseChange ℚbar)
    (T : ((fibreCurve a).baseChange ℚbar).toAffine.Point →+
      ((fibreCurve a).baseChange ℚbar).toAffine.Point)
    (hT : ∀ (x y : ℚbar) (hxy : ((fibreCurve a).baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', T (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h') :
    (∀ P, T P = P) ∨ (∀ P, T P = -P) := by
  obtain ⟨hc₄, hc₆⟩ := fibreCurve_c₄_c₆_ne_zero ha0 ha1
  set v := ((C.u⁻¹ : ℚbarˣ) : ℚbar) with hvdef
  have h4 := vc_u_pow_of_c₄ C hC hc₄
  have h6 := vc_u_pow_of_c₆ C hC hc₆
  have hv2 : v ^ 2 = 1 := by linear_combination h6 - v ^ 2 * h4
  have hW : (fibreCurve a).baseChange ℚbar = WeierstrassCurve.ofJNe0Or1728 a := by
    change (fibreCurve a).map (algebraMap ℚbar ℚbar) = _
    rw [Algebra.algebraMap_self, WeierstrassCurve.map_id, fibreCurve_eq ha0 ha1]
  have ha₁ : ((fibreCurve a).baseChange ℚbar).a₁ = a - 1728 := by
    rw [hW]; rfl
  have ha₂ : ((fibreCurve a).baseChange ℚbar).a₂ = 0 := by
    rw [hW]; rfl
  have ha₃ : ((fibreCurve a).baseChange ℚbar).a₃ = 0 := by
    rw [hW]; rfl
  have e1 := congrArg WeierstrassCurve.a₁ hC
  have e2 := congrArg WeierstrassCurve.a₂ hC
  have e3 := congrArg WeierstrassCurve.a₃ hC
  rw [variableChange_a₁, ha₁] at e1
  rw [variableChange_a₂, ha₁, ha₂] at e2
  rw [variableChange_a₃, ha₁, ha₃] at e3
  have hm : a - 1728 ≠ 0 := sub_ne_zero.2 ha1
  have hv : v = 1 ∨ v = -1 := by
    have : (v - 1) * (v + 1) = 0 := by linear_combination hv2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by linear_combination h)
  rcases hv with hv | hv
  · -- `u = 1`: the identity.
    rw [← hvdef, hv] at e1 e2 e3
    have hs : C.s = 0 := by
      have : (2 : ℚbar) * C.s = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have hr : C.r = 0 := by
      rw [hs] at e2
      have : (3 : ℚbar) * C.r = 0 := by linear_combination e2
      exact (mul_eq_zero.1 this).resolve_left three_ne_zero
    have ht : C.t = 0 := by
      rw [hr] at e3
      have : (2 : ℚbar) * C.t = 0 := by linear_combination e3
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    left
    intro P
    cases P with
    | zero => exact map_zero T
    | some x y hxy =>
      obtain ⟨h', e⟩ := hT x y hxy
      rw [e]
      have hx : vcXInv C x = x := by
        simp only [vcXInv, ← hvdef, hv, hr, one_pow, one_mul, sub_zero]
      have hy : vcYInv C x y = y := by
        simp only [vcYInv, ← hvdef, hv, hr, hs, ht, one_pow, one_mul, sub_zero, zero_mul]
      congr 1
  · -- `u = -1`: the negation.
    rw [← hvdef, hv] at e1 e2 e3
    have hs : C.s = -(a - 1728) := by linear_combination -e1 / 2
    have hr : C.r = 0 := by
      rw [hs] at e2
      have : (3 : ℚbar) * C.r = 0 := by linear_combination e2
      exact (mul_eq_zero.1 this).resolve_left three_ne_zero
    have ht : C.t = 0 := by
      rw [hr] at e3
      have : (2 : ℚbar) * C.t = 0 := by linear_combination -e3
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    right
    intro P
    cases P with
    | zero =>
      show T 0 = -0
      rw [map_zero, neg_zero]
    | some x y hxy =>
      obtain ⟨h', e⟩ := hT x y hxy
      rw [e, Point.neg_some]
      have hx : vcXInv C x = x := by
        simp only [vcXInv, ← hvdef, hv, hr, sub_zero]
        ring
      have hy : vcYInv C x y = ((fibreCurve a).baseChange ℚbar).toAffine.negY x y := by
        simp only [vcYInv, ← hvdef, hv, hr, hs, ht, sub_zero, Affine.negY]
        rw [ha₁, ha₃]
        ring
      congr 1

open scoped Classical in
/-- **Automorphisms of `E^ex_1728`**: `±1` and `(x, y) ↦ (-x, i y)`, `i² = -1`. -/
theorem aut_1728 (C : VariableChange ℚbar)
    (hC : C • Eex1728.baseChange ℚbar = Eex1728.baseChange ℚbar)
    (T : (Eex1728.baseChange ℚbar).toAffine.Point →+ (Eex1728.baseChange ℚbar).toAffine.Point)
    (hT : ∀ (x y : ℚbar) (hxy : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', T (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h') :
    (∀ P, T P = P) ∨ (∀ P, T P = -P) ∨
      ∃ i : ℚbar, i ^ 2 = -1 ∧ ∀ (x y : ℚbar) (hxy : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', T (.some x y hxy) = .some (-x) (i * y) h' := by
  have hW := Eex1728_baseChange
  have hc₄ : (Eex1728.baseChange ℚbar).c₄ ≠ 0 := by
    rw [hW]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, Eex1728]
    norm_num
  set v := ((C.u⁻¹ : ℚbarˣ) : ℚbar) with hvdef
  have h4 := vc_u_pow_of_c₄ C hC hc₄
  obtain ⟨hs, hr, ht⟩ := vc_rst_of_short C hC (by rw [hW]; rfl) (by rw [hW]; rfl) (by rw [hW]; rfl)
  have hpt : ∀ (x y : ℚbar) (hxy : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', T (.some x y hxy) = .some (v ^ 2 * x) (v ^ 3 * y) h' := by
    intro x y hxy
    obtain ⟨h', e⟩ := hT x y hxy
    have hx : vcXInv C x = v ^ 2 * x := by simp only [vcXInv, ← hvdef, hr, sub_zero]
    have hy : vcYInv C x y = v ^ 3 * y := by
      simp only [vcYInv, ← hvdef, hr, hs, ht, sub_zero, zero_mul]
    rw [hx, hy] at h'
    exact ⟨h', by rw [e]; congr 1⟩
  have hnegY : ∀ x y, (Eex1728.baseChange ℚbar).toAffine.negY x y = -y := by
    intro x y
    rw [hW]
    simp [Affine.negY, Eex1728]
  have h22 : (v ^ 2 - 1) * (v ^ 2 + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h22 with h | h
  · have hv : v = 1 ∨ v = -1 := by
      have : (v - 1) * (v + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (sub_eq_zero.1 h')
      · exact Or.inr (by linear_combination h')
    rcases hv with hv | hv
    · left
      intro P
      cases P with
      | zero => exact map_zero T
      | some x y hxy =>
        obtain ⟨h', e⟩ := hpt x y hxy
        rw [e]
        congr 1 <;> rw [hv] <;> ring
    · right; left
      intro P
      cases P with
      | zero =>
        show T 0 = -0
        rw [map_zero, neg_zero]
      | some x y hxy =>
        obtain ⟨h', e⟩ := hpt x y hxy
        rw [e, Point.neg_some]
        congr 1
        · rw [hv]; ring
        · rw [hnegY, hv]; ring
  · right; right
    refine ⟨v ^ 3, by linear_combination v ^ 2 * h4 + h, fun x y hxy => ?_⟩
    obtain ⟨h', e⟩ := hpt x y hxy
    have hv2 : v ^ 2 = -1 := by linear_combination h
    rw [hv2] at h'
    refine ⟨by convert h' using 1; ring, ?_⟩
    rw [e]
    congr 1
    rw [hv2]
    ring

open scoped Classical in
/-- **Automorphisms of `E^ex_0`**: `(x, y) ↦ (ζ x, η y)` with `ζ³ = 1`, `η² = 1`. -/
theorem aut_0 (C : VariableChange ℚbar)
    (hC : C • Eex0.baseChange ℚbar = Eex0.baseChange ℚbar)
    (T : (Eex0.baseChange ℚbar).toAffine.Point →+ (Eex0.baseChange ℚbar).toAffine.Point)
    (hT : ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', T (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h') :
    ∃ ζ η : ℚbar, ζ ^ 3 = 1 ∧ η ^ 2 = 1 ∧
      ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', T (.some x y hxy) = .some (ζ * x) (η * y) h' := by
  have hW := Eex0_baseChange
  have hc₆ : (Eex0.baseChange ℚbar).c₆ ≠ 0 := by
    rw [hW]
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, Eex0]
    norm_num
  set v := ((C.u⁻¹ : ℚbarˣ) : ℚbar) with hvdef
  have h6 := vc_u_pow_of_c₆ C hC hc₆
  obtain ⟨hs, hr, ht⟩ := vc_rst_of_short C hC (by rw [hW]; rfl) (by rw [hW]; rfl) (by rw [hW]; rfl)
  refine ⟨v ^ 2, v ^ 3, by linear_combination h6, by linear_combination h6, fun x y hxy => ?_⟩
  obtain ⟨h', e⟩ := hT x y hxy
  have hx : vcXInv C x = v ^ 2 * x := by simp only [vcXInv, ← hvdef, hr, sub_zero]
  have hy : vcYInv C x y = v ^ 3 * y := by
    simp only [vcYInv, ← hvdef, hr, hs, ht, sub_zero, zero_mul]
  rw [hx, hy] at h'
  exact ⟨h', by rw [e]; congr 1⟩

end Paper60.Descent

#print axioms Paper60.Descent.aut_ordinary
#print axioms Paper60.Descent.aut_1728
#print axioms Paper60.Descent.aut_0
