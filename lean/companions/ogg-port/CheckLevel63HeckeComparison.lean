import CheckLevel63HeckeConjugates
import CheckFourierDescent
import CheckDiamondDescent

/-! # Geometric and analytic automorphism groups of intermediate modular curves

For any positive level and subgroup of genus at least two, every automorphism
of the complex Fourier field preserves the image of its arithmetic counterpart.
Conjugation on the constants gives algebraic Laurent coefficients. Projecting
a numerator and denominator onto the algebraic closure descends the function.

The resulting group isomorphism sends an arithmetic field automorphism to the
biholomorphism whose pullback is its inverse. This matches the covariant
convention for the diamonds on the arithmetic Jacobian. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

section Laurent

variable (ι : ℚbar →ₐ[ℚ] ℂ) (K : IntermediateField ℚ (LaurentSeries ℚ))
local notation "Fa" => laurentBaseChange ℚbar K
local notation "Fc" => laurentBaseChange ℂ K

private theorem embedding_constants (c : ℚbar) :
    complexFourierEmbedding ι K (algebraMap ℚbar Fa c) = algebraMap ℂ Fc (ι c) := by
  apply Subtype.ext
  change coeffMap ι.toRingHom (algebraMap ℚbar (LaurentSeries ℚbar) c) =
    algebraMap ℂ (LaurentSeries ℂ) (ι c)
  rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
  rfl

/-- Descent along a given embedding of the constants, for any rational
Laurent-series field with finitely many complex automorphisms. -/
theorem exists_arithmeticAut_of_complex [Finite (Fc ≃ₐ[ℂ] Fc)] (b : Fc ≃ₐ[ℂ] Fc) :
    ∃ a : Fa ≃ₐ[ℚbar] Fa, ∀ x, complexFourierEmbedding ι K (a x) =
      b (complexFourierEmbedding ι K x) := by
  let e := complexFourierEmbedding ι K
  have he (u : Fc ≃ₐ[ℂ] Fc) (x : Fa) : ∃ y : Fa, e y = u (e x) :=
    exists_preimage_complexFourierEmbedding ι K _
      (coeff_mem_range_of_finite_fourierAut K ι u x)
  choose f hf using he
  let a : Fa ≃ₐ[ℚbar] Fa := {
    toFun := f b
    invFun := f b.symm
    left_inv x := e.injective (by rw [hf, hf, b.symm_apply_apply])
    right_inv x := e.injective (by rw [hf, hf, b.apply_symm_apply])
    map_add' x y := e.injective (by rw [hf, map_add, map_add, map_add, hf, hf])
    map_mul' x y := e.injective (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
    commutes' c := e.injective (by
      rw [hf, show e (algebraMap ℚbar Fa c) = _ from embedding_constants ι K c, b.commutes]) }
  exact ⟨a, hf b⟩

end Laurent

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ι : ℚbar →ₐ[ℚ] ℂ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))

local notation "U" => Analytic.Aut (gammaDelta N Δ)
local notation "K" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "Fc" => laurentBaseChange ℂ K

/-- A compact analytic automorphism has at most one arithmetic pullback. -/
theorem arithmeticAut_eq_of_common_descent {u : U} {a b : Ga}
    (ha : AnalyticAutDescends N Δ ι u a) (hb : AnalyticAutDescends N Δ ι u b) : a = b := by
  apply AlgEquiv.ext
  intro x
  exact (complexFourierEmbedding ι K).injective ((ha x).trans (hb x).symm)

include hg in
/-- Each biholomorphism has a unique arithmetic pullback in genus at least two. -/
theorem existsUnique_arithmeticAutDescends (u : U) : ∃! a : Ga, AnalyticAutDescends N Δ ι u a := by
  have : Finite (Fc ≃ₐ[ℂ] Fc) := finite_complexFourierAut N Δ hg
  obtain ⟨a, ha⟩ := exists_arithmeticAut_of_complex ι K (analyticAutComplex N Δ u)
  exact ⟨a, ha, fun _ hb ↦ arithmeticAut_eq_of_common_descent N Δ ι hb ha⟩

/-- Geometric automorphisms of the arithmetic Fourier field and compact analytic
automorphisms agree as groups. We use inverse pullback for the field action. -/
def fourierAutEquiv (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) : Ga ≃* U where
  toFun a := (exists_analyticAutDescends N Δ ι a⁻¹).choose
  invFun u := (existsUnique_arithmeticAutDescends N Δ ι hg u).choose⁻¹
  left_inv a := by
    apply inv_eq_iff_eq_inv.mpr
    exact arithmeticAut_eq_of_common_descent N Δ ι
      (existsUnique_arithmeticAutDescends N Δ ι hg _).choose_spec.1
      (exists_analyticAutDescends N Δ ι a⁻¹).choose_spec
  right_inv u := by
    apply analyticAut_eq_of_common_descent N Δ ι (exists_analyticAutDescends N Δ ι _).choose_spec
    rw [inv_inv]
    exact (existsUnique_arithmeticAutDescends N Δ ι hg u).choose_spec.1
  map_mul' a b := by
    apply analyticAut_eq_of_common_descent N Δ ι (exists_analyticAutDescends N Δ ι _).choose_spec
    rw [mul_inv_rev]
    exact analyticAutDescends_trans N Δ ι (exists_analyticAutDescends N Δ ι b⁻¹).choose_spec
      (exists_analyticAutDescends N Δ ι a⁻¹).choose_spec

theorem fourierAutEquiv_descends (a : Ga) :
    AnalyticAutDescends N Δ ι (fourierAutEquiv N Δ ι hg a) a⁻¹ :=
  (exists_analyticAutDescends N Δ ι a⁻¹).choose_spec

/-- This comparison takes the native field diamond to the analytic diamond
with the specified lower-right entry. -/
theorem fourierAutEquiv_diamond (γ : CongruenceSubgroup.Gamma0 N) :
    fourierAutEquiv N Δ ι hg (diamondAutHBar N Δ (gamma0UnitMap N γ)) =
      analyticDiamond N Δ γ :=
  analyticAut_eq_of_common_descent N Δ ι (fourierAutEquiv_descends N Δ ι hg _)
    (analyticDiamond_descends N Δ ι γ _ rfl)

include hg in
/-- The arithmetic and analytic automorphism counts agree at every such level. -/
theorem card_fourierAut_eq_analytic : Nat.card Ga = Nat.card U :=
  Nat.card_congr (fourierAutEquiv N Δ IsAlgClosed.lift hg).toEquiv

#print axioms exists_arithmeticAut_of_complex
#print axioms arithmeticAut_eq_of_common_descent
#print axioms existsUnique_arithmeticAutDescends
#print axioms fourierAutEquiv
#print axioms fourierAutEquiv_descends
#print axioms fourierAutEquiv_diamond
#print axioms card_fourierAut_eq_analytic

end
end Paper60.OggPort
