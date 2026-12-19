import Paper60.Level63CuspRatios
import Paper60.OpusBases.W2.Elliptic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.NumberTheory.ModularForms.WeakForm

/-! # Weak forms on the compact curve and their orders at interior points

For a finite-index `H ≤ SL(2, ℤ)`, a weight-zero weak form `φ` descends to a meromorphic function
`descend φ` on `X(H)`. At the orbit of `z ∈ ℍ`, with stabilizer of order `e` in the image of `H`
in `PSL(2, ℝ)`, its order is `ord_z φ / e` (`order_descend_ofQuotient`).

For a weight-two form `f` the weak form `f⁶/Δ` has order `6 ord_z f` at `z`; with the elliptic
congruence `e ∣ ord_z f + 1` (`W2.dvd_order_add_one`) this gives `interior_sixth`: the order of
`descend (f⁶/Δ)` at the orbit of `z` is `6n/e`, where `n = ord_z f` and `e ∣ n + 1`.
-/

namespace Paper60.OpusBases.W2

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient MulAction
open ModularForm
open scoped MatrixGroups ModularForm Manifold

noncomputable section

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]

/-- The point of `X(H)` over `τ ∈ ℍ`. -/
abbrev pt (H : Subgroup SL(2, ℤ)) (τ : ℍ) : Analytic.Curve H := ofQuotient (Quotient.mk _ τ)

theorem analyticAt_comp_ofComplex {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (z : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := by
  apply DifferentiableOn.analyticAt (s := {t : ℂ | 0 < t.im})
  · intro t ht
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hf (⟨t, ht⟩ : ℍ))).differentiableWithinAt
  · exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos

/-- The meromorphic function on `X(H)` of a weight-zero weak form. -/
def descend (φ : ℍ → ℂ) (hφ : IsWeakForm H 0 φ) : MeromorphicFunction (Analytic.Curve H) :=
  (Analytic.exists_meromorphicFunction_of_weakForm hφ).choose

@[simp]
theorem descend_apply (φ : ℍ → ℂ) (hφ : IsWeakForm H 0 φ) (τ : ℍ) :
    descend φ hφ (pt H τ) = ((φ τ : ℂ) : OnePoint ℂ) :=
  (Analytic.exists_meromorphicFunction_of_weakForm hφ).choose_spec τ

theorem descend_finitePart (φ : ℍ → ℂ) (hφ : IsWeakForm H 0 φ) (τ : ℍ) :
    (descend φ hφ).finitePart (pt H τ) = φ τ :=
  MeromorphicFunction.finitePart_of_eq_coe (descend_apply φ hφ τ)

/-- **The order of a descended weak form at an interior point.** -/
theorem order_descend_ofQuotient (φ : ℍ → ℂ) (hφ : IsWeakForm H 0 φ) (z : ℍ) :
    (Nat.card (stabilizer (Analytic.projectiveGroup H) z) : WithTop ℤ) *
        MeromorphicFunction.order (pt H z) (descend φ hφ) =
      _root_.meromorphicOrderAt (φ ∘ ofComplex) (z : ℂ) := by
  rw [MeromorphicFunction.order_apply]
  have key := meromorphicOrderAt_comp_ofQuotient_mk (Γ := Analytic.projectiveGroup H)
    ((descend φ hφ).finitePart) z
  have hfun : (descend φ hφ).finitePart ∘ ofQuotient ∘
      Quotient.mk (orbitRel (Analytic.projectiveGroup H) ℍ) = φ :=
    funext (descend_finitePart φ hφ)
  rw [hfun, UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex] at key
  exact key.symm

/-! ### The weak forms `f⁶/Δ` and `f g⁵/Δ` -/

omit [H.FiniteIndex] in
theorem isWeakForm_congr {k k' : ℤ} {f : ℍ → ℂ} (h : k = k') (hf : IsWeakForm H k f) :
    IsWeakForm H k' f :=
  h ▸ hf

/-- `f⁶/Δ` is a weight-zero weak form for a weight-two weak form `f`. -/
theorem isWeakForm_sixth {f : ℍ → ℂ} (hf : IsWeakForm H 2 f) :
    IsWeakForm H 0 (f ^ 6 * discriminant⁻¹) :=
  isWeakForm_congr (by norm_num) ((hf.pow 6).mul (isWeakForm_inv_discriminant.mono le_top))

/-- `f g⁵/Δ` is a weight-zero weak form for weight-two weak forms `f`, `g`. -/
theorem isWeakForm_mix {f g : ℍ → ℂ} (hf : IsWeakForm H 2 f) (hg : IsWeakForm H 2 g) :
    IsWeakForm H 0 (f * g ^ 5 * discriminant⁻¹) :=
  isWeakForm_congr (by norm_num)
    ((hf.mul (hg.pow 5)).mul (isWeakForm_inv_discriminant.mono le_top))

theorem analyticAt_inv_discriminant (z : ℍ) :
    AnalyticAt ℂ ((discriminant⁻¹ : ℍ → ℂ) ∘ ofComplex) (z : ℂ) :=
  analyticAt_comp_ofComplex (CuspForm.discriminant.holo'.inv discriminant_ne_zero) z

theorem meromorphicOrderAt_sixth {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {z : ℍ} {n : ℕ}
    (hn : analyticOrderAt (f ∘ ofComplex) (z : ℂ) = n) :
    _root_.meromorphicOrderAt ((f ^ 6 * discriminant⁻¹) ∘ ofComplex) (z : ℂ) =
      ((6 * n : ℕ) : ℤ) := by
  have ha := analyticAt_comp_ofComplex hf z
  have hd := analyticAt_inv_discriminant z
  have hsplit : (f ^ 6 * discriminant⁻¹) ∘ ofComplex =
      (f ∘ ofComplex) ^ 6 * ((discriminant⁻¹ : ℍ → ℂ) ∘ ofComplex) := rfl
  rw [hsplit, _root_.meromorphicOrderAt_mul (ha.meromorphicAt.pow 6) hd.meromorphicAt,
    _root_.meromorphicOrderAt_pow ha.meromorphicAt, ha.meromorphicOrderAt_eq, hn,
    hd.meromorphicOrderAt_eq, hd.analyticOrderAt_eq_zero.mpr]
  · push_cast
    rfl
  · simp [Function.comp_apply, ofComplex_apply, discriminant_ne_zero]

/-! ### Weight-two forms at elliptic points -/

/-- The image of `H` in `SL(2, ℝ)`. -/
abbrev liftGroup (H : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℝ) :=
  H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

omit [H.FiniteIndex] in
theorem liftGroup_map :
    (liftGroup H).map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) =
      Analytic.projectiveGroup H := by
  rw [liftGroup, Subgroup.map_map]
  rfl

omit [H.FiniteIndex] in
/-- A weight-two form for `H` transforms under the real lifts of `H`. -/
theorem transform_two {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2] (f : F) :
    ∀ g ∈ liftGroup H, ∀ τ : ℍ,
      f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 : ℤ) * f τ := by
  rintro _ ⟨γ, hγ, rfl⟩ τ
  have hmem : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ H.map (Matrix.SpecialLinearGroup.mapGL ℝ) :=
    Subgroup.mem_map_of_mem _ hγ
  have h := SlashInvariantForm.slash_action_eqn'' f hmem τ
  have he : Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.map
      (Int.castRingHom ℝ) γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
    ext i j
    simp
  rw [he]
  convert h using 2
  rw [← he]
  rfl

/-- **The elliptic congruence for weight-two forms on `H`.** -/
theorem dvd_order_add_one_form {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2] (f : F) (z : ℍ) {n : ℕ}
    (hn : analyticOrderAt ((f : ℍ → ℂ) ∘ ofComplex) (z : ℂ) = n) :
    Nat.card (stabilizer (Analytic.projectiveGroup H) z) ∣ n + 1 := by
  have : Finite (stabilizer (Analytic.projectiveGroup H) z) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  exact dvd_order_add_one liftGroup_map (transform_two f) (ModularFormClass.holo f) hn

/-- **Interior orders of `f⁶/Δ`.** For a weight-two form `f` vanishing to order `n` at `z`, the
descended function `f⁶/Δ` has order `a` at the orbit of `z` with `e a = 6 n`, and `e ∣ n + 1`,
where `e` is the order of the stabilizer of `z`. -/
theorem interior_sixth {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2] (f : F) (z : ℍ) {n : ℕ}
    (hn : analyticOrderAt ((f : ℍ → ℂ) ∘ ofComplex) (z : ℂ) = n) :
    (Nat.card (stabilizer (Analytic.projectiveGroup H) z) : WithTop ℤ) *
        MeromorphicFunction.order (pt H z)
          (descend _ (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f))) =
      ((6 * n : ℕ) : ℤ) ∧
    Nat.card (stabilizer (Analytic.projectiveGroup H) z) ∣ n + 1 :=
  ⟨(order_descend_ofQuotient _ _ z).trans (meromorphicOrderAt_sixth (ModularFormClass.holo f) hn),
    dvd_order_add_one_form f z hn⟩

end

end Paper60.OpusBases.W2
