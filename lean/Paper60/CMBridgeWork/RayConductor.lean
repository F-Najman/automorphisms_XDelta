import Paper60.CMBridgeWork.RayArtin
import Paper60.CMBridgeWork.RaySplit

/-! # Removing the chosen prime from finite Artin conductors

Each finite quotient may have its own abelian conductor. Away from the
Tate prime, the required input is a bound at each rational prime on the
sum of the discriminant and conductor-norm exponents. At the Tate prime
only the *other* prime of the quadratic field must be absent. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open Filter Topology
open scoped NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K] {N D p : ℕ}
    {P Q C : Ideal (𝓞 K)}

private theorem coprime_of_prime_not_dvd {R I : Ideal (𝓞 K)} (hR : R.IsMaximal)
    (h : ¬ R ∣ I) : IsCoprime I R := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra ht
  exact h (Ideal.dvd_iff_le.mpr (le_sup_left.trans (hR.eq_of_le ht le_sup_right).ge))

/-- The level constraint measured at rational primes away from p. -/
def LevelExponentsAway (D N p : ℕ) (C : Ideal (𝓞 K)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
    D.factorization ℓ + (absNorm C).factorization ℓ ≤ N.factorization ℓ

/-- Delete the full P-part from C. The remaining ideal has level dividing
N, with no loss of a factor at 2 or at the primes of the discriminant. -/
theorem remove_split_power (hp : p.Prime) (hpD : p.Coprime D)
    (hD : D ≠ 0) (hN : N ≠ 0)
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (he : span {(p : 𝓞 K)} = P * Q)
    (hC : C ≠ ⊥) (hQC : ¬ Q ∣ C) (h : LevelExponentsAway D N p C) :
    ∃ (f : Ideal (𝓞 K)) (m : ℕ), C = f * P ^ m ∧ D * absNorm f ∣ N := by
  obtain ⟨f, hf, hpf⟩ :=
    (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP0 hP) hC).exists_eq_pow_mul_and_not_dvd
  have hd : f ∣ C := hf.symm ▸ dvd_mul_left _ _
  have hqf : ¬ Q ∣ f := fun e ↦ hQC (e.trans hd)
  have hc : (absNorm f).Coprime p := by
    apply Ideal.absNorm_coprime_of_isCoprime_span_natCast
    rw [he]
    exact (coprime_of_prime_not_dvd (hP.isMaximal hP0) hpf).mul_right
      (coprime_of_prime_not_dvd (hQ.isMaximal hQ0) hqf)
  have h0 := absNorm_eq_zero_iff.not.mpr hC
  have hfd := absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  have hf0 : absNorm f ≠ 0 := ne_zero_of_dvd_ne_zero h0 hfd
  refine ⟨f, _, hf.trans (mul_comm _ _), (Nat.factorization_le_iff_dvd
    (mul_ne_zero hD hf0) hN).mp ?_⟩
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · by_cases hℓp : ℓ = p
    · subst ℓ
      rw [Nat.factorization_eq_zero_of_not_dvd
        (hp.coprime_iff_not_dvd.mp (hpD.mul_right hc.symm))]
      exact Nat.zero_le _
    · rw [Nat.factorization_mul hD hf0, Finsupp.add_apply]
      exact (Nat.add_le_add_left ((Nat.factorization_le_iff_dvd hf0 h0).mpr hfd ℓ) _).trans
        (h ℓ hℓ hℓp)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hℓ]
    exact Nat.zero_le _

section Finite

variable {U k : Type} [Group U] [NormedField k] {ψ : U →* kˣ} {ι : ℂ ≃+* k}
    {v : (ℕ → Bool) → Ideal (𝓞 K) → ℂˣ} {b : Ideal (𝓞 K)}

/-- At the given precision the character is detected by a finite abelian
extension with the indicated local conductor conditions. The prime-ideal
part asks only for arithmetic Frobenius lifts, with a choice of ordering
at split primes. Neither the finite extension nor that ordering needs to
be fixed across precisions. -/
def FiniteArtinAt (D N p : ℕ) (b Q : Ideal (𝓞 K)) (ψ : U →* kˣ) (ι : ℂ ≃+* k)
    (v : (ℕ → Bool) → Ideal (𝓞 K) → ℂˣ) (ε : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsAbelianGalois K L) (π : U →* (L ≃ₐ[K] L)) (l : ℕ → Bool),
    (∀ s t, π s = π t → ‖(ψ s : k) - (ψ t : k)‖ ≤ ε) ∧
    FrobeniusLifts b π ψ ι (v l) ∧
    ¬ Q ∣ (abelianConductor K L).finitePart ∧
    LevelExponentsAway D N p (abelianConductor K L).finitePart

/-- After removal of the P-powers, only finitely many residual ideals
are possible. A single residual ideal works at all precisions, even
without transition maps between the given finite extensions. -/
theorem exists_finiteRayPrecision_of_artin [IsTotallyComplex K]
    (hp : p.Prime) (hpD : p.Coprime D) (hD : D ≠ 0) (hN : N ≠ 0)
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (he : span {(p : 𝓞 K)} = P * Q)
    (hbP : b ≤ P) (hbN : b ≤ span {(N : 𝓞 K)})
    (h : ∀ ε : ℝ, 0 < ε → FiniteArtinAt D N p b Q ψ ι v ε) :
    ∃ f : Ideal (𝓞 K), D * absNorm f ∣ N ∧
      FiniteRayPrecision b f P (fun l a ↦ ι (primeProduct (v l) (span {a}) : ℂ)) := by
  let S : Set (Ideal (𝓞 K)) := {f | D * absNorm f ∣ N}
  have hS (f : Ideal (𝓞 K)) (hf : f ∈ S) : absNorm f ∣ N := (dvd_mul_left _ _).trans hf
  have hfin : S.Finite := (Ring.HasFiniteQuotients.finite_absNorm_le N).subset
    (fun f hf ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hS f hf))
  let T (f : Ideal (𝓞 K)) (ε : ℝ) : Prop :=
    ∃ (l : ℕ → Bool) (m : ℕ), ∀ a c : 𝓞 K,
      a ≠ 0 → span {a} ⊔ b = ⊤ → c ≠ 0 → span {c} ⊔ b = ⊤ →
      a - c ∈ f * P ^ m →
      ‖ι (primeProduct (v l) (span {a}) : ℂ) - ι (primeProduct (v l) (span {c}) : ℂ)‖ ≤ ε
  have ht : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ f ∈ S, T f ε := by
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨L, _, _, _, _, π, l, hπ, hv, hq, hc⟩ := h ε hε
    let C := abelianConductor K L
    obtain ⟨f, m, hm, hf⟩ := remove_split_power hp hpD hD hN hP hP0 hQ hQ0 he
      C.finitePart_ne_bot hq hc
    have hm0 : f * P ^ m ≠ ⊥ := hm ▸ C.finitePart_ne_bot
    have ha : IsAdmissibleModulus K L (Modulus.ofIdeal (f * P ^ m) hm0) := by
      apply (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr
      exact Modulus.dvd_iff.mpr ⟨dvd_of_eq hm, by rw [Modulus.infinitePart_eq_empty]; simp⟩
    have hbf := hbN.trans ((f.span_singleton_le_iff_mem).mpr
      (f.mem_of_dvd (Nat.cast_dvd_cast (hS f hf)) (absNorm_mem f)))
    exact ⟨f, hf, l, m, hv.congr hbf hbP hm0 ha hπ⟩
  obtain ⟨f, hf, hfreq⟩ := (hfin.frequently_exists (p := T)).mp ht
  refine ⟨f, hf, fun ε hε ↦ ?_⟩
  obtain ⟨δ, ⟨l, m, hl⟩, hδ⟩ :=
    (hfreq.and_eventually ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨l, m, fun a c ha hab hc hcb hac ↦ (hl a c ha hab hc hcb hac).trans hδ.le⟩

end Finite

#print axioms remove_split_power
#print axioms exists_finiteRayPrecision_of_artin

end
end Paper60.CMBridgeWork.IdealCharacters
