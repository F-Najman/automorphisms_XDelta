import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-!
# The quotient-genus bound in Lemma 3.3

Riemann–Hurwitz bounds the genus of the fixed field of a nontrivial finite
automorphism group. In characteristic zero and genus at least two, the
automorphism group itself is finite.
-/

namespace Paper60

open TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A nontrivial finite group of automorphisms of a function field with exact
constants has quotient genus at most half the original genus plus one half.
The nonnegative different term also allows wild ramification. -/
theorem twice_genus_fixedField_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (G : Subgroup (F ≃ₐ[k] F)) [Finite G]
    (hG : 2 ≤ Nat.card G) :
    2 * genus k (IntermediateField.fixedField G) ≤ genus k F + 1 := by
  let E := IntermediateField.fixedField G
  have hFE : IsFunctionField k E := hF.fixedField G
  have hexE : IsIntegrallyClosedIn k E := E.val.isIntegrallyClosedIn E.val.injective hex
  have hcard : Module.finrank E F = Nat.card G := (IsGaloisGroup.card_eq_finrank G E F).symm
  by_cases hgE : genus k E = 0
  · change 2 * genus k E ≤ genus k F + 1
    simp [hgE]
  have hhur := hurwitz_genus_formula (k' := k) hFE hF hexE hex
  rw [Module.finrank_self, Nat.cast_one, one_mul, one_mul, hcard] at hhur
  have hdiff := Divisor.degree_different_nonneg k F hFE
  have hG' : (2 : ℤ) ≤ Nat.card G := by exact_mod_cast hG
  have hEg : (0 : ℤ) ≤ 2 * (genus k E : ℤ) - 2 := by omega
  have hprod := mul_nonneg (sub_nonneg.mpr hG') hEg
  change 2 * genus k E ≤ genus k F + 1
  nlinarith only [hhur, hprod, hdiff]

/-- The quotient by a nonidentity automorphism of a curve of genus at least two
satisfies the bound in Lemma 3.3, over algebraically closed characteristic-zero
constants. -/
theorem twice_genus_automorphismQuotient_le [IsAlgClosed k] [CharZero k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F)
    {σ : F ≃ₐ[k] F} (hσ : σ ≠ 1) :
    2 * genus k (IntermediateField.fixedField (Subgroup.zpowers σ)) ≤ genus k F + 1 := by
  let : Infinite (Place k F) := Place.infinite hF
  have hex : IsIntegrallyClosedIn k F := by
    obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
    exact P.isIntegrallyClosedIn_of_degree_eq_one
      (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
  have := finite_algEquiv_of_two_le_genus hF hex (fun _ ↦ Nat.cast_injective.injOn) hg
  apply twice_genus_fixedField_le hF hex
  rw [Nat.card_zpowers]
  have hp := orderOf_pos σ
  have hn : orderOf σ ≠ 1 := fun he ↦ hσ (orderOf_eq_one_iff.mp he)
  omega

end Paper60
