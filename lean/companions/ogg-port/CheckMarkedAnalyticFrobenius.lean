import CheckDiamondDescent

/-! Eichler–Shimura after a prescribed diamond correction of the analytic Tate operators. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve Paper60.GonalityBridge Paper60.OggHecke
open TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime]

local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "T" => Module.End ℤ_[p] (TateModule p (AnalyticPicZero X))

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The compact analytic diamond itself acts by pushforward. -/
abbrev analyticDiamondTate (γ : Gamma0 N) : T :=
  analyticAutTate N Δ p (analyticDiamond N Δ γ)

private theorem analyticAutTate_refl (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X) :
    analyticAutTate N Δ p (Diffeomorph.refl _ _ _) = 1 := by
  have h : AnalyticAutDescends N Δ ι (Diffeomorph.refl _ _ _) 1 := by
    intro x
    rw [AlgEquiv.one_apply, MeromorphicFunction.comapAlgEquiv_refl]
    exact ((analyticFourierEquiv N Δ).apply_symm_apply _).symm
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (analyticArithmeticTateEquiv N Δ p ι x₀).surjective y
  change analyticAutTate N Δ p (Diffeomorph.refl _ _ _)
      (analyticArithmeticTate N Δ p ι x₀ x) = analyticArithmeticTate N Δ p ι x₀ x
  rw [analyticAutTate_on_arithmetic N Δ p ι x₀ _ _ h, inv_one]
  congr 1
  apply Subtype.ext
  funext n
  exact one_smul (xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ) ((x : ℕ → JH N Δ) n)

theorem analyticDiamondTate_mul_inverse (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X) (γ : Gamma0 N) :
    analyticDiamondTate N Δ p γ * analyticInverseDiamondTate N Δ p γ = 1 := by
  change analyticAutTate N Δ p (analyticDiamond N Δ γ) *
    analyticAutTate N Δ p (analyticDiamond N Δ γ).symm = 1
  rw [← analyticAutTate_comp, Diffeomorph.symm_trans_self, analyticAutTate_refl N Δ p ι x₀]

theorem analyticInverseDiamondTate_mul_diamond (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X) (γ : Gamma0 N) :
    analyticInverseDiamondTate N Δ p γ * analyticDiamondTate N Δ p γ = 1 := by
  change analyticAutTate N Δ p (analyticDiamond N Δ γ).symm *
    analyticAutTate N Δ p (analyticDiamond N Δ γ) = 1
  rw [← analyticAutTate_comp, Diffeomorph.self_trans_symm, analyticAutTate_refl N Δ p ι x₀]

theorem analyticTateGaloisRep_commutes_inverseDiamond (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (s : ℚbar ≃ₐ[ℚ] ℚbar) (γ : Gamma0 N) (d : (ZMod N)ˣ) (hd : gamma0UnitMap N γ = d) :
    Commute (analyticTateGaloisRep N Δ p ι x₀ s) (analyticInverseDiamondTate N Δ p γ) := by
  let a := arithmeticDiamond N Δ d
  let g := arithmeticGalois (xHFunctionField N Δ) s
  have hfix : arithmeticAutGaloisConj N Δ s a = a := by
    have he := arithmeticAutGaloisConj_semilinear N Δ s a
    rw [show arithmeticGalois (xHFunctionField N Δ) s = g from rfl,
      arithmeticGalois_commutes_diamond N Δ s d, mul_assoc, mul_inv_cancel, mul_one] at he
    exact AlgEquiv.ext fun x => congrArg (fun h => SemilinearAut.toRingAut h x) he
  have h := analyticInverseDiamond_descends N Δ ι γ d hd
  exact analyticAutTate_galois_covariance N Δ p ι x₀ s a _ _ h (hfix.symm ▸ h)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The defined normalization of the Hecke operator applies the positive diamond
at the output of the analytic correspondence. -/
def markedAnalyticHeckeTate (hg : ¬ ℓ ∣ N) (γ : Gamma0 N) : T :=
  analyticDiamondTate N Δ p γ * analyticHeckeTate N Δ ℓ p hg

/-- The defined normalization of a coefficient Frobenius operator applies the positive
chosen diamond after coefficient transport. -/
def markedAnalyticFrobeniusTate (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (γ : Gamma0 N) (s : ℚbar ≃ₐ[ℚ] ℚbar) : T :=
  analyticDiamondTate N Δ p γ * analyticTateGaloisRep N Δ p ι x₀ s

/-- The corresponding inverse first applies the inverse diamond and then inverse coefficient
transport. -/
def markedAnalyticInverseFrobeniusTate (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (γ : Gamma0 N) (s : ℚbar ≃ₐ[ℚ] ℚbar) : T :=
  analyticTateGaloisRep N Δ p ι x₀ s⁻¹ * analyticInverseDiamondTate N Δ p γ

theorem markedAnalyticFrobeniusTate_mul_inverse (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (γ : Gamma0 N) (s : ℚbar ≃ₐ[ℚ] ℚbar) :
    markedAnalyticFrobeniusTate N Δ p ι x₀ γ s *
      markedAnalyticInverseFrobeniusTate N Δ p ι x₀ γ s = 1 := by
  rw [markedAnalyticFrobeniusTate, markedAnalyticInverseFrobeniusTate,
    mul_assoc, ← mul_assoc (analyticTateGaloisRep N Δ p ι x₀ s), ← map_mul, mul_inv_cancel,
    map_one, one_mul, analyticDiamondTate_mul_inverse N Δ p ι x₀]

theorem markedAnalyticInverseFrobeniusTate_mul_frobenius (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (γ : Gamma0 N) (s : ℚbar ≃ₐ[ℚ] ℚbar) :
    markedAnalyticInverseFrobeniusTate N Δ p ι x₀ γ s *
      markedAnalyticFrobeniusTate N Δ p ι x₀ γ s = 1 := by
  rw [markedAnalyticFrobeniusTate, markedAnalyticInverseFrobeniusTate,
    mul_assoc, ← mul_assoc (analyticInverseDiamondTate N Δ p γ),
    analyticInverseDiamondTate_mul_diamond N Δ p ι x₀, one_mul, ← map_mul, inv_mul_cancel,
    map_one]

/-- Eichler–Shimura for the defined diamond-corrected analytic Tate operators. -/
theorem markedAnalyticHeckeTate_eichlerShimura (hg : ¬ ℓ ∣ N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) :
    markedAnalyticHeckeTate N Δ p ℓ hg γ = markedAnalyticFrobeniusTate N Δ p ι x₀ γ σ +
      ℓ • (analyticDiamondTate N Δ p γ * markedAnalyticInverseFrobeniusTate N Δ p ι x₀ γ σ) := by
  rw [markedAnalyticHeckeTate, analyticHeckeTate_eq_frobenius_add_inverse_of_representative
    N Δ ℓ p hg hs hne γ hγ ι x₀ A hA σ hσ, markedAnalyticFrobeniusTate,
    markedAnalyticInverseFrobeniusTate, mul_add, mul_smul_comm,
    (analyticTateGaloisRep_commutes_inverseDiamond N Δ p ι x₀ σ⁻¹ γ (primeDiamond hg) hγ).eq]

#print axioms analyticTateGaloisRep_commutes_inverseDiamond
#print axioms markedAnalyticFrobeniusTate_mul_inverse
#print axioms markedAnalyticInverseFrobeniusTate_mul_frobenius
#print axioms markedAnalyticHeckeTate_eichlerShimura

end
end Paper60.OggPort
