import Paper60.CMBridgeWork.PrimePowerUnits

/-! # Units modulo a product of coprime ideals -/

namespace Paper60.CMBridgeWork.IdealCharacters

variable {R : Type*} [CommRing R]

private noncomputable def unitsQuotientMulEquivProd (P Q : Ideal R) (hPQ : IsCoprime P Q) :
    (R ⧸ P * Q)ˣ ≃* (R ⧸ P)ˣ × (R ⧸ Q)ˣ :=
  (Units.mapEquiv (Ideal.quotientMulEquivQuotientProd P Q hPQ).toMulEquiv).trans
    MulEquiv.prodUnits

/-- The order of the unit group modulo a product of coprime ideals is multiplicative. -/
theorem card_units_mul_of_isCoprime (P Q : Ideal R) (hPQ : IsCoprime P Q) :
    Nat.card (R ⧸ P * Q)ˣ = Nat.card (R ⧸ P)ˣ * Nat.card (R ⧸ Q)ˣ := by
  rw [Nat.card_congr (unitsQuotientMulEquivProd P Q hPQ).toEquiv, Nat.card_prod]

/-- Reduction at a product of coprime ideal powers is surjective on units. -/
theorem units_factor_pow_mul_surjective (P Q : Ideal R) (hPQ : IsCoprime P Q)
    {x y : ℕ × ℕ} (hxy : y ≤ x) :
    Function.Surjective (Units.map (Ideal.Quotient.factor
      (Ideal.mul_mono (Ideal.pow_le_pow_right hxy.1) (Ideal.pow_le_pow_right hxy.2) :
        P ^ x.1 * Q ^ x.2 ≤ P ^ y.1 * Q ^ y.2)).toMonoidHom) := by
  let E := unitsQuotientMulEquivProd (P ^ x.1) (Q ^ x.2) hPQ.pow_left.pow_right
  let F := unitsQuotientMulEquivProd (P ^ y.1) (Q ^ y.2) hPQ.pow_left.pow_right
  let hprod : P ^ x.1 * Q ^ x.2 ≤ P ^ y.1 * Q ^ y.2 :=
    Ideal.mul_mono (Ideal.pow_le_pow_right hxy.1) (Ideal.pow_le_pow_right hxy.2)
  intro u
  obtain ⟨a, ha⟩ := units_factorPow_surjective P hxy.1 (F u).1
  obtain ⟨b, hb⟩ := units_factorPow_surjective Q hxy.2 (F u).2
  let w := E.symm (a, b)
  have hw : E w = (a, b) := E.apply_symm_apply _
  have hwa : (E w).1 = a := congrArg Prod.fst hw
  have hwb : (E w).2 = b := congrArg Prod.snd hw
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective w.val
  refine ⟨w, F.injective (Prod.ext ?_ ?_)⟩
  · rw [← ha, ← hwa]
    apply Units.ext
    change (Ideal.quotientMulEquivQuotientProd _ _ hPQ.pow_left.pow_right
      (Ideal.Quotient.factor hprod w.val)).fst =
      Ideal.Quotient.factorPow P hxy.1 (Ideal.quotientMulEquivQuotientProd _ _ hPQ.pow_left.pow_right w.val).fst
    rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.quotientMulEquivQuotientProd_fst, ← hr]
    rfl
  · rw [← hb, ← hwb]
    apply Units.ext
    change (Ideal.quotientMulEquivQuotientProd _ _ hPQ.pow_left.pow_right
      (Ideal.Quotient.factor hprod w.val)).snd =
      Ideal.Quotient.factorPow Q hxy.2 (Ideal.quotientMulEquivQuotientProd _ _ hPQ.pow_left.pow_right w.val).snd
    rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.quotientMulEquivQuotientProd_snd, ← hr]
    rfl

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.card_units_mul_of_isCoprime
#print axioms Paper60.CMBridgeWork.IdealCharacters.units_factor_pow_mul_surjective
