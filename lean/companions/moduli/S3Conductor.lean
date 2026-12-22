import S3TwistCM
import CheckConductorDescent

/-! The twist convention in §2 and the conductor statement with both
newforms indicated explicitly. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
variable {N R m : ℕ} [NeZero N] [NeZero R] [NeZero m] (F : Newform N 2) (G : Newform R 2)
  (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)

/-- The chosen semisimple attached representations respect twisting,
including imprimitive twists and auxiliary primes dividing either level. -/
theorem realized_twist (ψ : DirichletCharacter ℂ m) (κ : CyclotomicField m ℚ →ₐ[ℚ] Qb)
    (ht : TwistBy F G ψ) :
    Nonempty (Representation.Equiv
      (scalarTwist (realization F p ι).ρ (Paper60.OggPort.dirichletGaloisCharacter ψ ι.toRingHom κ))
      (realization G p ι).ρ) := by
  let A := realization F p ι
  let B := realization G p ι
  let χ := Paper60.OggPort.dirichletGaloisCharacter ψ ι.toRingHom κ
  have hs : (scalarTwist A.ρ χ).IsSemisimpleRepresentation :=
    (scalarTwistSubrepresentationOrderIso A.ρ χ).complementedLattice_iff.mpr A.attached.semisimple
  have he := twist_character F G ι.toRingHom A.ρ B.ρ A.attached.goodTrace B.attached.goodTrace
    A.attached.continuous_character B.attached.continuous_character κ ψ ht.1 ht.2
  exact equiv_of_character_eq (scalarTwist A.ρ χ) B.ρ A.attached.rank B.attached.rank
    hs B.attached.semisimple he

/-- Paper 60, Lemma 3.1(b). No condition on CM or primitivity. -/
theorem lemma31b (ψ : DirichletCharacter ℂ m) (ht : TwistBy F G ψ) {M : ℕ} [NeZero M]
    (hF : N ∣ M) (hG : R ∣ M) (κ : CyclotomicField M ℚ →ₐ[ℚ] Qb)
    (κm : CyclotomicField m ℚ →ₐ[ℚ] Qb) :
    ψ.conductor ∣ M ∧
      ∀ σ : Qb ≃ₐ[ℚ] Qb, (∀ x, σ (κ x) = κ x) → Paper60.OggPort.dirichletGaloisCharacter ψ ι.toRingHom κm σ = 1 := by
  obtain ⟨hc,hk⟩ := primitiveTwist_conductor_and_kernel F ψ hF (ht.1 ▸ hG) ι.toRingHom κ κm
  exact ⟨hc,fun σ hσ => hk ((levelCyclotomicCharacter_eq_one_iff_fixes M κ σ).mpr hσ)⟩

#print axioms realized_twist
#print axioms lemma31b
end
end Paper60.Twist
