import Paper60.CMBridgeWork.RibetModulus
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.RamificationInertia.Galois

/-! # The discriminant restriction from trivial inertia -/

namespace Paper60.CMBridgeWork.IdealCharacters

open scoped NumberField

/-- In a Galois number field, trivial inertia at one prime over q excludes q
from the discriminant. Galois transitivity supplies the other primes over q. -/
theorem not_dvd_discr_of_trivial_inertia {F : Type} [Field F] [NumberField F]
    [IsGalois ℚ F] {q : ℕ} (hq : q.Prime) (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal)
    (hqQ : (q : 𝓞 F) ∈ Q) (hI : Q.inertia (F ≃ₐ[ℚ] F) = ⊥) :
    ¬ (q : ℤ) ∣ NumberField.discr F := by
  have : Fact q.Prime := ⟨hq⟩
  have : Q.LiesOver (Ideal.span {(q : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff hQ.ne_top).mpr hqQ
  have : Algebra.IsUnramifiedAt ℤ Q := by
    apply Ideal.ramificationIdx_eq_one_iff.mp
    rw [← Ideal.card_inertia_eq_ramificationIdx ℤ (F ≃ₐ[ℚ] F) Q, hI, Subgroup.card_bot]
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F)
    (Nat.prime_iff_prime_int.mp hq)).mpr
  intro P hP hpP
  exact Ideal.isUnramifiedAt_of_isUnramifiedAt_of_isGaloisGroup
    (Ideal.span {(q : ℤ)}) Q P (F ≃ₐ[ℚ] F)

end Paper60.CMBridgeWork.IdealCharacters
