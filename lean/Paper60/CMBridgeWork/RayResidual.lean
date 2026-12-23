import Paper60.CMBridgeWork.RaySupport
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded

/-! # The residual character determines conductor exponents at small primes

If q is the residue field cardinality and p > q, every finite quotient of
the local unit group has order prime to p. A character value congruent
to one modulo the maximal ideal cannot become any closer to one on
raising it to a power prime to p. Thus the local exponent at every
precision is bounded by the exponent of the residual character field.
The argument applies to two arbitrary finite abelian subextensions of
the ambient Galois extension that satisfy the specified kernel equalities. -/

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal IntermediateField IsDedekindDomain TauCeti
open TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension

noncomputable section

variable {K Ω k : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [NormedField k] [IsUltrametricDist k] {p : ℕ}

/-- The geometric sum is a unit whenever the exponent is a unit and
the argument lies in the open unit ball around one. -/
theorem norm_pow_sub_one_eq_of_unit_exponent {x : k} (hx : ‖x - 1‖ < 1)
    {n : ℕ} (hn : ‖(n : k)‖ = 1) : ‖x ^ n - 1‖ = ‖x - 1‖ := by
  have hx' := norm_eq_one_of_norm_one_sub_lt_one ((norm_sub_rev _ _).trans_lt hx)
  have he : ‖(n : k) - ∑ i ∈ Finset.range n, x ^ i‖ < ‖(n : k)‖ := by
    rw [hn, norm_sub_rev]
    have h := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (s := Finset.range n) (f := fun i ↦ x^i - 1) (norm_nonneg (x - 1))
      (fun i _ ↦ norm_pow_sub_one_le_norm_sub_one hx'.le i)
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      using h.trans_lt hx
  rw [← geom_sum_mul, norm_mul, ← IsUltrametricDist.norm_eq_of_norm_sub_lt_left he, hn, one_mul]

section Artin

variable (M L : IntermediateField K Ω) [FiniteDimensional K M] [FiniteDimensional K L]
    [NumberField M] [NumberField L] [IsAbelianGalois K M] [IsAbelianGalois K L]

/-- Simultaneously realize the Artin symbols in both character fields.
The compositum avoids choosing any inclusion between the two fields. -/
theorem exists_simultaneous_artin (c : IdeleClassGroup (𝓞 K) K) :
    ∃ s : Ω ≃ₐ[K] Ω,
      AlgEquiv.restrictNormalHom M s = ideleClassArtinMap K M c ∧
      AlgEquiv.restrictNormalHom L s = ideleClassArtinMap K L c := by
  let T := M ⊔ L
  have : NumberField T := NumberField.of_module_finite K T
  have : IsAbelianGalois K T := IsAbelianGalois.sup M L
  obtain ⟨s, hs⟩ := (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := T) Ω)
    (ideleClassArtinMap K T c)
  have h (E : IntermediateField K Ω) [NumberField E] [IsAbelianGalois K E] (hle : E ≤ T) :
      AlgEquiv.restrictNormalHom E s = ideleClassArtinMap K E c := by
    let i := IntermediateField.inclusion hle
    rw [← restrictNormalHom_ideleClassArtinMap i, ← hs]
    apply AlgEquiv.ext
    intro x
    apply i.injective
    change i (AlgEquiv.restrictNormalHom E s x) = i (i.restrictNormalHom (AlgEquiv.restrictNormalHom T s) x)
    rw [i.restrictNormalHom_commutes]
    apply Subtype.val_injective
    change ((AlgEquiv.restrictNormalHom E s x : E) : Ω) = _
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    rfl
  exact ⟨s, h M le_sup_left, h L le_sup_right⟩

omit [IsGalois K Ω] [FiniteDimensional K L] in
private theorem artin_unit_eq_one (v : HeightOneSpectrum (𝓞 K)) {i : ℕ}
    (hi : (abelianConductor K L).exponent v ≤ i)
    {u : (v.adicCompletion K)ˣ} (hu : u ∈ unitFiltration (v.adicCompletion K) i) :
    ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1 := by
  rw [← MonoidHom.mem_ker, ker_ideleClassArtinMap]
  exact (exponent_abelianConductor_le_iff v).mp hi u hu

/-- At residue field size q < p, each finite character field's conductor
exponent is at most that of its reduction modulo the maximal ideal. -/
theorem exponent_le_residual (v : HeightOneSpectrum (𝓞 K))
    (hp : p.Prime) (hq : absNorm v.asIdeal < p)
    (hunit : ∀ n : ℕ, p.Coprime n → ‖(n : k)‖ = 1)
    (φ : (Ω ≃ₐ[K] Ω) →* kˣ) {ε : ℝ}
    (hM : ∀ s, AlgEquiv.restrictNormalHom M s = 1 ↔ ‖(φ s : k) - 1‖ < 1)
    (hL : ∀ s, AlgEquiv.restrictNormalHom L s = 1 ↔ ‖(φ s : k) - 1‖ < ε) :
    (abelianConductor K L).exponent v ≤ (abelianConductor K M).exponent v := by
  apply (exponent_abelianConductor_le_iff v).mpr
  intro u hu
  let c := IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u
  obtain ⟨s, hsM, hsL⟩ := exists_simultaneous_artin M L c
  have hx : ‖(φ s : k) - 1‖ < 1 := (hM s).mp (hsM.trans (artin_unit_eq_one M v le_rfl hu))
  let j := (abelianConductor K L).exponent v
  let n := (unitFiltration (v.adicCompletion K) (j + 1)).relIndex
    (unitFiltration (v.adicCompletion K) 0)
  have hn : p.Coprime n := by
    unfold n
    rw [relIndex_unitFiltration_succ_zero,
      HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]
    have h0 := absNorm_eq_zero_iff.not.mpr v.ne_bot
    have h1 := absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
    exact (hp.coprime_iff_not_dvd.mpr (fun h ↦
      (Nat.le_of_dvd (by omega : 0 < absNorm v.asIdeal - 1) h).not_gt (by omega))).mul_right
      ((hp.coprime_iff_not_dvd.mpr (fun h ↦ hq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h))).pow_right _)
  have hpow : u ^ n ∈ unitFiltration (v.adicCompletion K) (j+1) :=
    Subgroup.pow_relIndex_mem _ (unitFiltration_antitone (Nat.zero_le _) hu)
  have he : AlgEquiv.restrictNormalHom L (s ^ n) = 1 := by
    rw [map_pow, hsL, ← map_pow]
    unfold c
    rw [← map_pow]
    exact artin_unit_eq_one L v (Nat.le_succ j) hpow
  have hε := (hL _).mp he
  rw [map_pow, Units.val_pow_eq_pow_val, norm_pow_sub_one_eq_of_unit_exponent hx (hunit n hn)] at hε
  rw [← ker_ideleClassArtinMap, MonoidHom.mem_ker]
  exact hsL.symm.trans ((hL _).mpr hε)

end Artin

/-- For a quadratic field and p larger than N², all primes above divisors
of N have norm less than p. If the support outside p lies over N, a bound
on those exponents transfers to the corresponding absolute norms. -/
theorem norm_factorization_le_of_exponents {N : ℕ} (hN : N ≠ 0)
    (hK : Module.finrank ℚ K = 2) (hp : p.Prime) (hlarge : N ^ 2 < p)
    {A B : Modulus K}
    (hs : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p → ¬ ℓ ∣ absNorm A.finitePart)
    (he : ∀ v : HeightOneSpectrum (𝓞 K), absNorm v.asIdeal < p →
      A.exponent v ≤ B.exponent v)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    (absNorm A.finitePart).factorization ℓ ≤ (absNorm B.finitePart).factorization ℓ := by
  let m := A.support.sup A.exponent
  have hd : B.finitePart * span {(p : 𝓞 K)} ^ m ≤ A.finitePart := by
    intro x hx
    apply A.mem_finitePart_of_forall_mem_pow_exponent
    intro v hv
    have hm : A.exponent v ≤ m := Finset.le_sup (f := A.exponent) ((A.mem_support_iff v).mpr hv)
    obtain ⟨r, n, hn, hr, hpr, hvn⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hrv : span {(r : 𝓞 K)} ≤ v.asIdeal := (v.asIdeal.span_singleton_le_iff_mem).mpr hr
    by_cases hrp : r = p
    · subst r
      exact Ideal.pow_le_pow_right hm ((Ideal.pow_right_mono hrv m) (Ideal.mul_le_right hx))
    have hrN : r ∣ N := by
      by_contra ht
      apply hs r hpr ht hrp
      have hrn : r ∣ absNorm v.asIdeal := hvn ▸ dvd_pow_self _ hn.ne'
      exact hrn.trans (absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hv))
    have hq : absNorm v.asIdeal < p := by
      have e := absNorm_dvd_absNorm_of_le hrv
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK] at e
      exact (Nat.le_of_dvd (pow_pos hpr.pos _) e).trans_lt
        ((Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hrN) _).trans_lt hlarge)
    exact Ideal.pow_le_pow_right (he v hq)
      ((Ideal.dvd_iff_le.mp (B.pow_exponent_dvd_finitePart v)) (Ideal.mul_le_left hx))
  have hd' := absNorm_dvd_absNorm_of_le hd
  rw [map_mul, map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, ← pow_mul] at hd'
  have hn := pow_ne_zero (2*m) hp.ne_zero
  have h := (Nat.factorization_le_iff_dvd (NeZero.ne _) (mul_ne_zero (NeZero.ne _) hn)).mpr hd' ℓ
  have hnot : ¬ ℓ ∣ p ^ (2*m) := fun h ↦
    hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h))
  rwa [Nat.factorization_mul (NeZero.ne _) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot, add_zero] at h

#print axioms norm_pow_sub_one_eq_of_unit_exponent
#print axioms exists_simultaneous_artin
#print axioms exponent_le_residual
#print axioms norm_factorization_le_of_exponents

end
end Paper60.CMBridgeWork.IdealCharacters
