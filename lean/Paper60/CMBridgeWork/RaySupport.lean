import Paper60.CMBridgeWork.RayConductor
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-! # Support of finite Artin conductors

A prime not dividing the absolute discriminant of the finite field
cannot contribute to its conductor over the CM field. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal IsDedekindDomain TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]

/-- At a prime of K, the exponent in the conductor vanishes exactly
when one prime of the abelian extension above it is unramified. -/
theorem not_dvd_conductor_iff_unramified {Q : Ideal (𝓞 K)}
    (hQ : Q.IsPrime) (h0 : Q ≠ ⊥) (W : Ideal (𝓞 L)) [W.IsPrime] [W.LiesOver Q] :
    ¬ Q ∣ (abelianConductor K L).finitePart ↔ Algebra.IsUnramifiedAt (𝓞 K) W := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ, h0⟩
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨W, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot h0 W⟩
  have : w.asIdeal.LiesOver v.asIdeal := ‹W.LiesOver Q›
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  change ¬ v.asIdeal ∣ (abelianConductor K L).finitePart ↔
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal
  rw [← Modulus.mem_support_iff, Modulus.mem_support_iff_exponent_ne_zero, not_ne_iff,
    exponent_abelianConductor v w, conductorExponent_eq_zero_iff,
    TauCeti.isUnramified_iff_ramificationIndex_eq_one,
    HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]

/-- In particular, a good rational prime is absent even from the norm
of the relative conductor. -/
theorem not_dvd_conductor_of_not_dvd_discr {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hd : ¬ (ℓ : ℤ) ∣ discr L) : ¬ ℓ ∣ absNorm (abelianConductor K L).finitePart := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  apply hℓ.coprime_iff_not_dvd.mp
  apply Nat.Coprime.symm
  apply Ideal.absNorm_coprime_of_isCoprime_span_natCast
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra ht
  obtain ⟨Q, hQ, hsup⟩ := Ideal.exists_le_maximal _ ht
  have hdiv := Ideal.dvd_iff_le.mpr (le_sup_left.trans hsup)
  have hQℓ : Q.LiesOver (span {(ℓ : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff hQ.ne_top).mpr
      ((Q.span_singleton_le_iff_mem).mp (le_sup_right.trans hsup))
  have h0 := Ideal.ne_bot_of_liesOver_of_ne_bot
    (show span {(ℓ : ℤ)} ≠ ⊥ by simp [hℓ.ne_zero]) Q
  obtain ⟨W, hW, hWQ⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 L)))
  have hWℓ := Ideal.LiesOver.trans W Q (span {(ℓ : ℤ)})
  have : Algebra.IsUnramifiedAt ℤ W :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp hℓ)).mp hd W hW hWℓ
  exact ((not_dvd_conductor_iff_unramified hQ.isPrime h0 W).mpr
    (Algebra.IsUnramifiedAt.of_restrictScalars ℤ W)) hdiv

#print axioms not_dvd_conductor_iff_unramified
#print axioms not_dvd_conductor_of_not_dvd_discr

end Paper60.CMBridgeWork.IdealCharacters
