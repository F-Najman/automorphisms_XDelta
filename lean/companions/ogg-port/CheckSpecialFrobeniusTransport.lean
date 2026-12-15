import CheckSpecialFrobeniusDescent

/-! Transport of the Frobenius calculation across an isomorphism of
algebraically closed constant fields, followed by its action on Pic⁰. -/

set_option autoImplicit false

namespace Paper60.Specialization

open ModularCurve AlgebraicCurve
noncomputable section

variable (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) {ℓ : ℕ} [Fact ℓ.Prime]
  {K E : Type} [Field K] [Field E] [IsAlgClosed K] [IsAlgClosed E]
  [CharP K ℓ] [CharP E ℓ] (n : ℕ) (e : K ≃+* E)
local notation "Γ" => CohCarrier.GammaH N Δ
local notation "X" => xHFunctionFieldC K N Δ
local notation "Y" => xHFunctionFieldC E N Δ
local notation "FK" => qExpCoeffRingAut Γ (iterateFrobeniusEquiv K ℓ n)
local notation "FE" => qExpCoeffRingAut Γ (iterateFrobeniusEquiv E ℓ n)

theorem coeffFieldEquiv_frobenius (x : X) :
    coeffFieldEquiv N Δ e (FK x) = FE (coeffFieldEquiv N Δ e x) := by
  apply Subtype.ext
  change coeffMap e.toRingHom (coeffMap (iterateFrobeniusEquiv K ℓ n).toRingHom
    (x : LaurentSeries K)) = coeffMap (iterateFrobeniusEquiv E ℓ n).toRingHom
      (coeffMap e.toRingHom (x : LaurentSeries K))
  rw [coeffMap_coeffMap, coeffMap_coeffMap]
  apply coeffMap_congr
  exact RingHom.ext fun a => map_pow e a (ℓ ^ n)

include e in
theorem transport_frobenius_commutes
    (h : ∀ (σ : X ≃ₐ[K] X) (x : X), FK (σ x) = σ (FK x))
    (τ : Y ≃ₐ[E] Y) (y : Y) : FE (τ y) = τ (FE y) := by
  let r := coeffFieldEquiv N Δ e.symm
  have he := h (coeffAutHom N Δ e.symm τ) (r y)
  change FK (r (τ (r.symm (r y)))) = r (τ (r.symm (FK (r y)))) at he
  have hf : r (FE y) = FK (r y) := coeffFieldEquiv_frobenius N Δ n e.symm y
  rw [← hf, r.symm_apply_apply y, r.symm_apply_apply (FE y)] at he
  apply r.injective
  exact (coeffFieldEquiv_frobenius N Δ n e.symm (τ y)).trans he

local notation "Z" => qExpFunctionFieldC K Γ
local notation "Fr" => qExpCoeffSemilinearAut Γ (iterateFrobeniusEquiv K ℓ n)

theorem pic0_commutes_of_frobenius
    (h : ∀ (σ : Z ≃ₐ[K] Z) (x : Z), FK (σ x) = σ (FK x))
    (σ : Z ≃ₐ[K] Z) (z : Pic0 K Z) : Fr • (σ • z) = σ • (Fr • z) := by
  have he : Fr * SemilinearAut.ofAlgAut σ = SemilinearAut.ofAlgAut σ * Fr := by
    apply Subtype.ext
    apply Prod.ext
    · apply RingEquiv.ext
      exact h σ
    · rfl
  change Fr • (SemilinearAut.ofAlgAut σ • z) = SemilinearAut.ofAlgAut σ • (Fr • z)
  rw [← mul_smul, ← mul_smul, he]

end
end Paper60.Specialization

#print axioms Paper60.Specialization.coeffFieldEquiv_frobenius
#print axioms Paper60.Specialization.transport_frobenius_commutes
#print axioms Paper60.Specialization.pic0_commutes_of_frobenius
