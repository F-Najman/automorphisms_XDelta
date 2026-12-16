import CheckIntersectionDifferential

/-! # The real dual metric on period coordinates

A row of complex periods pairs with a differential by taking the real
part of its value on the column of coefficients. The metric dual of
this functional transports a positive form to the period space.
-/

set_option autoImplicit false
namespace Paper60.OggHecke
noncomputable section

/-- A common positive form on period coordinates for every adjoint pair
of complex-linear operators on the space of differentials. -/
theorem exists_positive_period_pairing {n : ℕ} (W : Type) [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis (Fin n) ℂ W)
    (h : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hs : ∀ x y, h x y = h y x)
    (hp : ∀ x, x ≠ 0 → 0 < h x x) :
    ∃ g : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ,
      (∀ x y, g x y = g y x) ∧ (∀ x, x ≠ 0 → 0 < g x x) ∧
      ∀ (T B : Module.End ℂ W), (∀ x y, h (T x) y = h x (B y)) →
      ∀ x y, g (Matrix.vecMulLinear (LinearMap.toMatrix b b T) x) y =
        g x (Matrix.vecMulLinear (LinearMap.toMatrix b b B) y) := by
  have : Module.Finite ℂ W := Module.Finite.of_basis b
  have : Module.Finite ℝ W := Module.Finite.trans ℂ W
  have hi : Function.Injective h := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    by_contra hne
    exact (hp x hne).ne' (by rw [hx]; rfl)
  have hb : Function.Bijective h := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap_self])).mp hi⟩
  let P : (Fin n → ℂ) →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    ((dotProductBilin ℝ ℝ).compl₂ (b.equivFun.toLinearMap.restrictScalars ℝ)).compr₂
      Complex.reLm
  have hP (x : Fin n → ℂ) (w : W) : P x w = (dotProduct x (b.equivFun w)).re := rfl
  have hPi : Function.Injective P := by
    intro x y he
    have hc (i : Fin n) (z : ℂ) : (x i * z).re = (y i * z).re := by
      have hh := DFunLike.congr_fun he (b.equivFun.symm (Pi.single i z))
      rwa [hP, hP, LinearEquiv.apply_symm_apply, dotProduct_single, dotProduct_single] at hh
    funext i
    exact Complex.ext (by simpa using hc i 1) (by simpa using hc i Complex.I)
  let H := LinearEquiv.ofBijective h hb
  let e := H.symm.toLinearMap.comp P
  have he (x : Fin n → ℂ) : h (e x) = P x := H.apply_symm_apply (P x)
  have hT (T : Module.End ℂ W) (x : Fin n → ℂ) (w : W) :
      P (Matrix.vecMulLinear (LinearMap.toMatrix b b T) x) w = P x (T w) := by
    change (dotProduct (Matrix.vecMul x (LinearMap.toMatrix b b T)) (b.repr w)).re =
      (dotProduct x (b.repr (T w))).re
    rw [← Matrix.dotProduct_mulVec, LinearMap.toMatrix_mulVec_repr]
  refine ⟨h.compl₁₂ e e, fun x y => hs _ _, ?_, ?_⟩
  · intro x hx
    have hiE : Function.Injective e := H.symm.injective.comp hPi
    exact hp (e x) (fun hz => hx (hiE (hz.trans (map_zero e).symm)))
  · intro T B hadj x y
    have heB : e (Matrix.vecMulLinear (LinearMap.toMatrix b b B) y) = T (e y) := by
      apply hi
      apply LinearMap.ext
      intro w
      rw [he, hT, hadj, he]
    change h (e _) (e y) = h (e x) (e _)
    rw [heB, he, hT, he]

#print axioms exists_positive_period_pairing

end
end Paper60.OggHecke
