import CheckCorollary34
import CheckAnalyticAutRealization
import CheckDiamondDescent
import CheckTwistedHecke

set_option autoImplicit false

/-! Corollary 3.4 supplies the diamond identity in the analytic
Frobenius argument, with the conversion between the two diamond labels. -/

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve
  Paper60.GonalityBridge Paper60.Hecke Paper60.OggHecke
open TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "ΓΔ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "D" => arithmeticDiamond N Δ

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The arithmetic pullback of geometric conjugation by the positive diamond. -/
theorem analyticPositiveDiamondConjugate_descends
    (ι : ℚbar →ₐ[ℚ] ℂ) (γ : Gamma0 N) (d : (ZMod N)ˣ) (hγ : gamma0UnitMap N γ = d)
    {u : Analytic.Aut ΓΔ} {a : Fa ≃ₐ[ℚbar] Fa} (hu : AnalyticAutDescends N Δ ι u a) :
    AnalyticAutDescends N Δ ι (((analyticDiamond N Δ γ).symm.trans u).trans
      (analyticDiamond N Δ γ)) (D d * a * (D d)⁻¹) :=
  analyticAutDescends_trans N Δ ι
    (analyticAutDescends_trans N Δ ι (analyticInverseDiamond_descends N Δ ι γ d hγ) hu)
    (analyticDiamond_descends N Δ ι γ d hγ)

/-- The positive diamond formula for the arithmetic field gives Corollary 3.4's
geometric identity on the compact curve. -/
theorem analyticDiamondConjugation_of_cyclotomicConj
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (γ : Gamma0 N) (d : (ZMod N)ˣ) (hγ : gamma0UnitMap N γ = d)
    (s : Gal) (a : Fa ≃ₐ[ℚbar] Fa) (u v : Analytic.Aut ΓΔ)
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ s a))
    (hconj : cyclotomicDiamondConj N Δ κ s a = D d * a * (D d)⁻¹) :
    v = ((analyticDiamond N Δ γ).symm.trans u).trans (analyticDiamond N Δ γ) := by
  rw [hconj] at hv
  exact analyticAut_eq_of_common_descent N Δ ι hv
    (analyticPositiveDiamondConjugate_descends N Δ ι γ d hγ hu)

variable (p : ℕ) [Fact p.Prime]

private theorem analyticAutTate_eq_of_common_descent (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    {u v : Analytic.Aut ΓΔ} {a : Fa ≃ₐ[ℚbar] Fa}
    (hu : AnalyticAutDescends N Δ ι u a) (hv : AnalyticAutDescends N Δ ι v a) :
    analyticAutTate N Δ p u = analyticAutTate N Δ p v := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (analyticArithmeticTateEquiv N Δ p ι x₀).surjective x
  exact (analyticAutTate_on_arithmetic N Δ p ι x₀ u a hu y).trans
    (analyticAutTate_on_arithmetic N Δ p ι x₀ v a hv y).symm

/-- The arithmetic diamond conjugation at the square of a cyclotomic lift
gives the analytic inverse-diamond intertwiner between its two conjugates. -/
theorem analyticInverseDiamondTate_of_cyclotomicConj
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (γ : Gamma0 N) (d : (ZMod N)ˣ) (hγ : gamma0UnitMap N γ = d)
    (s : Gal) (hd : levelCyclotomicCharacter N κ s = d)
    (a : Fa ≃ₐ[ℚbar] Fa) (v w : Analytic.Aut ΓΔ)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ s a))
    (hw : AnalyticAutDescends N Δ ι w (arithmeticAutGaloisConj N Δ s⁻¹ a))
    (hconj : cyclotomicDiamondConj N Δ κ (s * s) a = D d * a * (D d)⁻¹) :
    analyticInverseDiamondTate N Δ p γ * analyticAutTate N Δ p w =
      analyticAutTate N Δ p v * analyticInverseDiamondTate N Δ p γ := by
  let δ := (analyticDiamond N Δ γ).symm
  have hδ := analyticInverseDiamond_descends N Δ ι γ d hγ
  have h := inverseDiamond_conjugates_coefficient_conjugates N Δ κ d s hd a hconj
  have h' : arithmeticAutGaloisConj N Δ s⁻¹ a * D d =
      D d * arithmeticAutGaloisConj N Δ s a := calc
    _ = D d * ((D d)⁻¹ * arithmeticAutGaloisConj N Δ s⁻¹ a * D d) := by group
    _ = _ := congrArg (D d * ·) h
  have hleft := analyticAutDescends_trans N Δ ι hw hδ
  have hright := analyticAutDescends_trans N Δ ι hδ hv
  change AnalyticAutDescends N Δ ι (w.trans δ) (arithmeticAutGaloisConj N Δ s⁻¹ a * D d) at hleft
  change AnalyticAutDescends N Δ ι (δ.trans v) (D d * arithmeticAutGaloisConj N Δ s a) at hright
  rw [h'] at hleft
  have ht := analyticAutTate_eq_of_common_descent N Δ p ι x₀ hleft hright
  rw [analyticAutTate_comp, analyticAutTate_comp] at ht
  exact ht

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Proposition 3.5 for the analytic correspondence in coefficient coordinates.
The diamond identity is obtained from the square-lift formula in Corollary 3.4. -/
theorem analyticHeckePicard_twisted_of_cyclotomicConj
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hsFrob : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (u v w : Analytic.Aut ΓΔ)
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ s a))
    (hw : AnalyticAutDescends N Δ ι w (arithmeticAutGaloisConj N Δ s⁻¹ a))
    (hconj : cyclotomicDiamondConj N Δ κ (s * s) a =
      D (primeDiamond hg) * a * (D (primeDiamond hg))⁻¹) :
    (picardAction N ℓ Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (picardAction N ℓ Δ hg) := by
  have hd := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hsFrob
  exact analyticHeckePicard_twisted_of_tate N Δ ℓ p hg hs x₀ u v
    (analyticHeckeTate_twisted_of_covariance N Δ ℓ p hg hs hne γ hγ ι x₀ A hA s hsFrob u v w
      (analyticAutTate_galois_covariance N Δ p ι x₀ s a u v hu hv)
      (analyticAutTate_galois_covariance_inv N Δ p ι x₀ s a u w hu hw)
      (analyticInverseDiamondTate_of_cyclotomicConj N Δ p κ ι x₀ γ _ hγ s hd a v w hv hw hconj))

/-- The compact analytic Hecke action with the positive diamond at its output. -/
def markedAnalyticHeckePicard (hg : ¬ ℓ ∣ N) (γ : Gamma0 N) :
    AddMonoid.End (AnalyticPicZero XΔ) :=
  (analyticBiholomorphPicZero (analyticDiamond N Δ γ)).comp (picardAction N ℓ Δ hg)

omit [NeZero N] in
private theorem analyticDiamond_comp_of_conjugate (γ : Gamma0 N) (v v' : Analytic.Aut ΓΔ)
    (h : v' = ((analyticDiamond N Δ γ).symm.trans v).trans (analyticDiamond N Δ γ)) :
    v.trans (analyticDiamond N Δ γ) = (analyticDiamond N Δ γ).trans v' := by
  let δ := analyticDiamond N Δ γ
  rw [h]
  apply Diffeomorph.ext
  intro x
  change δ (v x) = δ (v (δ.symm (δ x)))
  rw [δ.symm_apply_apply]

/-- Proposition 3.5 for the diamond-corrected compact analytic correspondence and the
cyclotomic twist of Galois. The original and conjugate automorphisms are realized by
scalar extension. The square-lift formula is the input from Corollary 3.4. -/
theorem markedAnalyticHeckePicard_twisted_of_cyclotomicConj
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hsFrob : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (u v' : Analytic.Aut ΓΔ)
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv' : AnalyticAutDescends N Δ ι v' (cyclotomicDiamondConj N Δ κ s a))
    (hconj : cyclotomicDiamondConj N Δ κ (s * s) a =
      D (primeDiamond hg) * a * (D (primeDiamond hg))⁻¹) :
    (markedAnalyticHeckePicard N Δ ℓ hg γ).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v').comp (markedAnalyticHeckePicard N Δ ℓ hg γ) := by
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι (arithmeticAutGaloisConj N Δ s a)
  obtain ⟨w, hw⟩ := exists_analyticAutDescends N Δ ι (arithmeticAutGaloisConj N Δ s⁻¹ a)
  have he := analyticHeckePicard_twisted_of_cyclotomicConj N Δ p ℓ hg hs hne γ hγ κ ι x₀
    A hA s hsFrob a u v w hu hv hw hconj
  have hd := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hsFrob
  have hvc := analyticPositiveDiamondConjugate_descends N Δ ι γ (primeDiamond hg) hγ hv
  have ht : cyclotomicDiamondConj N Δ κ s a =
      D (primeDiamond hg) * arithmeticAutGaloisConj N Δ s a * (D (primeDiamond hg))⁻¹ := by
    rw [cyclotomicDiamondConj, hd]
  rw [ht] at hv'
  have hvEq := analyticAut_eq_of_common_descent N Δ ι hv' hvc
  have hcomp := congrArg (fun f : Analytic.Aut ΓΔ => analyticBiholomorphPicZero f)
    (analyticDiamond_comp_of_conjugate N Δ γ v v' hvEq)
  rw [analyticAutPicard_comp, analyticAutPicard_comp] at hcomp
  apply AddMonoidHom.ext
  intro x
  change analyticBiholomorphPicZero (analyticDiamond N Δ γ)
      ((picardAction N ℓ Δ hg) ((analyticBiholomorphPicZero u) x)) =
    analyticBiholomorphPicZero v' (analyticBiholomorphPicZero (analyticDiamond N Δ γ)
      ((picardAction N ℓ Δ hg) x))
  rw [show (picardAction N ℓ Δ hg) ((analyticBiholomorphPicZero u) x) =
    analyticBiholomorphPicZero v ((picardAction N ℓ Δ hg) x) from DFunLike.congr_fun he x]
  exact DFunLike.congr_fun hcomp ((picardAction N ℓ Δ hg) x)

#print axioms analyticDiamondConjugation_of_cyclotomicConj
#print axioms analyticInverseDiamondTate_of_cyclotomicConj
#print axioms analyticHeckePicard_twisted_of_cyclotomicConj
#print axioms markedAnalyticHeckePicard_twisted_of_cyclotomicConj

end
end Paper60.OggPort
