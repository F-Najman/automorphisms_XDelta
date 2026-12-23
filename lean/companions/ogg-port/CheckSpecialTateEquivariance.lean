import CheckSpecialFrobeniusDescent

/-! Section 8. Conjugation of geometric automorphisms by a semilinear
automorphism acts equivariantly on the rational Tate module. For coefficient
Frobenius, its iterates give exactly the field actions used in descent. -/

set_option autoImplicit false

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve

noncomputable section

section Semilinear

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem ofAlgAut_injective :
    Function.Injective (SemilinearAut.ofAlgAut : (F ≃ₐ[K] F) →* SemilinearAut K F) := by
  intro σ τ h
  exact AlgEquiv.ext fun x => congrArg (fun u => SemilinearAut.toRingAut u x) h

private def conjAlg (g : SemilinearAut K F) (σ : F ≃ₐ[K] F) : F ≃ₐ[K] F where
  toRingEquiv := SemilinearAut.toRingAut (g * SemilinearAut.ofAlgAut σ * g⁻¹)
  commutes' t := by
    refine (SemilinearAut.commutes _ _).trans ?_
    simp

private theorem ofAlgAut_conjAlg (g : SemilinearAut K F) (σ : F ≃ₐ[K] F) :
    SemilinearAut.ofAlgAut (conjAlg g σ) = g * SemilinearAut.ofAlgAut σ * g⁻¹ := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change SemilinearAut.baseAut (SemilinearAut.ofAlgAut (conjAlg g σ)) =
    SemilinearAut.baseAut (g * SemilinearAut.ofAlgAut σ * g⁻¹)
  simp
  exact (mul_inv_cancel _).symm

/-- Semilinear change of coefficients acts on the geometric automorphism group. -/
def specialConj (g : SemilinearAut K F) : (F ≃ₐ[K] F) ≃* (F ≃ₐ[K] F) where
  toFun := conjAlg g
  invFun := conjAlg g⁻¹
  left_inv σ := ofAlgAut_injective (by rw [ofAlgAut_conjAlg, ofAlgAut_conjAlg]; group)
  right_inv σ := ofAlgAut_injective (by rw [ofAlgAut_conjAlg, ofAlgAut_conjAlg]; group)
  map_mul' σ τ := ofAlgAut_injective (by
    rw [ofAlgAut_conjAlg, map_mul, map_mul, ofAlgAut_conjAlg, ofAlgAut_conjAlg]
    group)

theorem specialConj_mul (g : SemilinearAut K F) (σ : F ≃ₐ[K] F) :
    SemilinearAut.ofAlgAut (specialConj g σ) * g = g * SemilinearAut.ofAlgAut σ := by
  change SemilinearAut.ofAlgAut (conjAlg g σ) * g = _
  rw [ofAlgAut_conjAlg, mul_assoc, inv_mul_cancel, mul_one]

/-- The arithmetic Frobenius convention on the Tate module is covariant for
the automorphisms of the function field. -/
theorem special_tate_equivariant (p : ℕ) [Fact p.Prime] (g : SemilinearAut K F)
    (σ : F ≃ₐ[K] F) :
    rationalGaloisRep p (Pic0 K F) (SemilinearAut K F) g *
        rationalGaloisRep p (Pic0 K F) (F ≃ₐ[K] F) σ =
      rationalGaloisRep p (Pic0 K F) (F ≃ₐ[K] F) (specialConj g σ) *
        rationalGaloisRep p (Pic0 K F) (SemilinearAut K F) g := by
  let ρ := rationalGaloisRep p (Pic0 K F) (SemilinearAut K F)
  change ρ g * ρ (SemilinearAut.ofAlgAut σ) = ρ (SemilinearAut.ofAlgAut (specialConj g σ)) * ρ g
  rw [← map_mul, ← map_mul, specialConj_mul]

theorem specialConj_iterate_mul (g : SemilinearAut K F) (n : ℕ) (σ : F ≃ₐ[K] F) :
    SemilinearAut.ofAlgAut ((specialConj g)^[n] σ) * g ^ n = g ^ n * SemilinearAut.ofAlgAut σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mul_assoc, specialConj_mul, mul_assoc,
      ih, mul_assoc]

end Semilinear

variable (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K ℓ]
local notation "Γ" => CohCarrier.GammaH N Δ
local notation "X" => qExpFunctionFieldC K Γ

theorem arithFrob_pow (n : ℕ) :
    qExpArithFrobC ℓ K Γ ^ n = qExpCoeffSemilinearAut Γ (iterateFrobeniusEquiv K ℓ n) := by
  rw [iterateFrobeniusEquiv_eq_pow, ← qExpCoeffSemilinearAutHom_apply, map_pow]
  rfl

/-- A fixed point of the iterated conjugation commutes with the corresponding
coefficient power map on every function. -/
theorem frobenius_commutes_of_iterate (n : ℕ) (σ : X ≃ₐ[K] X)
    (h : (specialConj (qExpArithFrobC ℓ K Γ))^[n] σ = σ) (x : X) :
    qExpCoeffRingAut Γ (iterateFrobeniusEquiv K ℓ n) (σ x) =
      σ (qExpCoeffRingAut Γ (iterateFrobeniusEquiv K ℓ n) x) := by
  have he := specialConj_iterate_mul (qExpArithFrobC ℓ K Γ) n σ
  rw [h, arithFrob_pow] at he
  exact congrArg (fun u => SemilinearAut.toRingAut u x) he.symm

#print axioms specialConj
#print axioms specialConj_mul
#print axioms special_tate_equivariant
#print axioms specialConj_iterate_mul
#print axioms arithFrob_pow
#print axioms frobenius_commutes_of_iterate

end
end Paper60.Specialization
