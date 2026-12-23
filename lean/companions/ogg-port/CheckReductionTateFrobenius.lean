import CheckReductionTate
import CheckSpecialTateEquivariance

/-!
# Frobenius on the two fibres in §8

Conjugate the action of the entire special-fibre automorphism group back to
the arithmetic rational Tate module. On the specialized subgroup this is the
original field action. The Frobenius on this space is the actual Galois action
and the Frobenius on the residue field acts on Laurent coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve IsLocalRing

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => ℚbar ≃ₐ[ℚ] ℚbar

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N)
  (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
  (p : ℕ) [Fact p.Prime] (hpℓ : p ≠ ℓ)

local notation "Γ" => CohCarrier.GammaH N Δ
local notation "k" => ResidueField A
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fs" => qExpFunctionFieldC k Γ
local notation "Jₛ" => Pic0 k Fs
local notation "G" => Fs ≃ₐ[k] Fs
local notation "rV" => reductionRationalTateEquiv N Δ hℓ A hA p hpℓ
local notation "ρₛ" => rationalGaloisRep p Jₛ G

/-- Via reduction, every special-fibre automorphism acts on the arithmetic
rational Tate module, even when it does not lift to characteristic zero. -/
def specializationRep : G →* Module.End ℚ_[p] (RationalTateModule p (JH N Δ)) :=
  ((rV).symm.conjRingEquiv.toRingHom.toMonoidHom).comp ρₛ

local notation "ρ" => specializationRep N Δ hℓ A hA p hpℓ

theorem specializationRep_injective (h : Function.Injective ρₛ) : Function.Injective ρ :=
  (rV).symm.conjRingEquiv.injective.comp h

theorem specializationRep_specialization (hg : 0 < genusFF ℚbar Fa) (τ : Fa ≃ₐ[ℚbar] Fa) :
    ρ (specialization N Δ hℓ A hA hg τ) = rationalGaloisRep p (JH N Δ) (Fa ≃ₐ[ℚbar] Fa) τ := by
  apply LinearMap.ext
  intro x
  apply (rV).injective
  change rV ((rV).symm (ρₛ (specialization N Δ hℓ A hA hg τ) (rV x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (reductionRationalTateEquiv_specialization N Δ hℓ A hA p hpℓ hg τ x).symm

variable [CharP (ResidueField A) ℓ] [IsAlgClosed (ResidueField A)]
  (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ)
local notation "Fr" => qExpArithFrobC ℓ k Γ
local notation "Fₛ" => rationalGaloisRep p Jₛ (SemilinearAut k Fs) Fr
local notation "Fₐ" => rationalGaloisRep p (JH N Δ) Gal σ

include hσ in
theorem specializationRep_frobenius (g : G) : Fₐ * ρ g = ρ (specialConj Fr g) * Fₐ := by
  let c := (rV).symm.conjRingEquiv
  have he : c Fₛ = Fₐ := by
    refine LinearMap.ext fun x => ?_
    change (rV).symm (Fₛ (rV x)) = _
    rw [← reductionRationalTateEquiv_frobenius N Δ hℓ A hA p hpℓ σ hσ,
      LinearEquiv.symm_apply_apply]
  have hc := congrArg c (special_tate_equivariant p Fr g)
  rw [map_mul, map_mul, he] at hc
  exact hc

#print axioms specializationRep
#print axioms specializationRep_injective
#print axioms specializationRep_specialization
#print axioms specializationRep_frobenius

end

end Paper60.Specialization
