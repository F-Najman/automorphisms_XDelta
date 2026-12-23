import CheckRibetResidual

/-! # A fixed modulus away from the Tate prime

For every CM packet at p > N² all finite character fields have the
same conductor away from p once the precision reaches the maximal ideal.
The finite part of the residual conductor therefore works for every
precision of the principal ideal product after multiplying by a power
of (p). This applies to both split and inert primes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 NumberField Ideal CMThetaForms TauCeti
open TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField Classical ModularForm

noncomputable section

namespace Ribet

local notation "ℚbar" => AlgebraicClosure ℚ

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* PadicAlgCl p}
    {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ} {g : Newform N 2}
    {M L : IntermediateField K ℚbar} {ε : ℝ}

/-- The finer quotient fixes a larger field. -/
theorem CutsOut.le (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {δ : ℝ} (hM : CutsOut hd κ ψ δ M) (hL : CutsOut hd κ ψ ε L) (h : ε ≤ δ) : M ≤ L := by
  have : IsGalois K ℚbar := IsGalois.tower_top_of_isGalois ℚ K ℚbar
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.le_fixedField_iff_le_fixingSubgroup]
  intro s hs
  let t := (cmGalEquiv hK hD hd κ).symm s
  have he (z : ℚbar) : t.val z = s z := cmGalEquiv_symm_apply hK hD hd κ s z
  have hfix := (IntermediateField.mem_fixingSubgroup_iff L s).mp hs
  have ht := (hL t).mp fun z ↦ (he z).trans (hfix z z.property)
  apply (IntermediateField.mem_fixingSubgroup_iff M s).mpr
  exact fun z hz ↦ (he z).symm.trans ((hM t).mpr (ht.trans_le h) ⟨z,hz⟩)

variable [NumberField M] [NumberField L] [IsAbelianGalois K M] [IsAbelianGalois K L]

omit [IsAbelianGalois K M] [IsAbelianGalois K L] in
/-- At successively finer precisions the conductors grow by divisibility. -/
theorem CutsOut.conductor_dvd (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {δ : ℝ} (hM : CutsOut hd κ ψ δ M) (hL : CutsOut hd κ ψ ε L) (h : ε ≤ δ) :
    (abelianConductor K M).finitePart ∣ (abelianConductor K L).finitePart := by
  let i := IntermediateField.inclusion (hM.le hd κ hK hD hL h)
  let : Algebra M L := i.toRingHom.toAlgebra
  have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq fun x ↦ (i.commutes x).symm
  exact (Modulus.dvd_iff.mp (abelianConductor_dvd_abelianConductor L)).1

variable [FiniteDimensional K M] [FiniteDimensional K L]

/-- Beyond the residual precision, the exponent at each rational prime
other than p is constant. -/
theorem norm_factorization_eq_residual (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hM : CutsOut hd κ ψ 1 M) (hL : CutsOut hd κ ψ ε L)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    (absNorm (abelianConductor K L).finitePart).factorization ℓ =
      (absNorm (abelianConductor K M).finitePart).factorization ℓ := by
  apply le_antisymm (norm_factorization_le_residual hd κ hg hK hD hpN hε hM hL hℓ hℓp)
  exact (Nat.factorization_le_iff_dvd (NeZero.ne _) (NeZero.ne _)).mpr
    (absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hM.conductor_dvd hd κ hK hD hL hε'))) ℓ

/-- At every prime of K away from p all conductor exponents are
bounded by their residual values. This includes the primes over N. -/
theorem exponent_le_residual_away (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p)
    (hε : 0 < ε) (hM : CutsOut hd κ ψ 1 M) (hL : CutsOut hd κ ψ ε L)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    (abelianConductor K L).exponent v ≤ (abelianConductor K M).exponent v := by
  by_cases hs : v ∈ (abelianConductor K L).support
  · obtain ⟨r,n,hn,hr,hpr,hvn⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hrp : r ≠ p := fun h ↦ hv (h ▸ hr)
    have hrN : r ∣ N := by
      by_contra ht
      apply not_dvd_conductor_of_cmFrobenius hd κ hg L hε hL hpr ht hrp
      have hrn : r ∣ absNorm v.asIdeal := hvn ▸ dvd_pow_self _ hn.ne'
      exact hrn.trans (absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp
        (((abelianConductor K L).mem_support_iff v).mp hs)))
    apply exponent_le_residual_field hd κ hK hD hM hL
    have e := absNorm_dvd_absNorm_of_le ((v.asIdeal.span_singleton_le_iff_mem).mpr hr)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK] at e
    exact (Nat.le_of_dvd (pow_pos hpr.pos _) e).trans_lt
      ((Nat.pow_le_pow_left (Nat.le_of_dvd (NeZero.pos N) hrN) _).trans_lt hpN)
  · rw [not_iff_not.mpr ((abelianConductor K L).mem_support_iff_exponent_ne_zero v),
      not_not] at hs
    exact hs.le.trans (Nat.zero_le _)

theorem exponent_eq_residual_away (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hM : CutsOut hd κ ψ 1 M) (hL : CutsOut hd κ ψ ε L)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    (abelianConductor K L).exponent v = (abelianConductor K M).exponent v := by
  apply le_antisymm (exponent_le_residual_away hd κ hg hK hD hpN hε hM hL v hv)
  exact ((abelianConductor K L).pow_dvd_finitePart_iff_le_exponent v).mp
    (((abelianConductor K M).pow_exponent_dvd_finitePart v).trans
      (hM.conductor_dvd hd κ hK hD hL hε'))

/-- Every conductor divides the fixed residual conductor multiplied
by a suitable power of the rational prime p. -/
theorem conductor_dvd_residual_mul_pow (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p)
    (hε : 0 < ε) (hM : CutsOut hd κ ψ 1 M) (hL : CutsOut hd κ ψ ε L) :
    ∃ m : ℕ, (abelianConductor K L).finitePart ∣
      (abelianConductor K M).finitePart * span {(p : 𝓞 K)} ^ m := by
  let A := abelianConductor K L
  let B := abelianConductor K M
  let m := A.support.sup A.exponent
  refine ⟨m, Ideal.dvd_iff_le.mpr ?_⟩
  intro x hx
  apply A.mem_finitePart_of_forall_mem_pow_exponent
  intro v hv
  by_cases h : (p : 𝓞 K) ∈ v.asIdeal
  · have hm : A.exponent v ≤ m := Finset.le_sup (f := A.exponent) ((A.mem_support_iff v).mpr hv)
    have hle := (v.asIdeal.span_singleton_le_iff_mem).mpr h
    exact Ideal.pow_le_pow_right hm ((Ideal.pow_right_mono hle m) (Ideal.mul_le_right hx))
  · have he := exponent_le_residual_away hd κ hg hK hD hpN hε hM hL v h
    exact Ideal.pow_le_pow_right he
      ((Ideal.dvd_iff_le.mp (B.pow_exponent_dvd_finitePart v)) (Ideal.mul_le_left hx))

omit [FiniteDimensional K M] [IsScalarTower ℚ K ℚbar] in
private theorem conductor_dvd_power (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hM : CutsOut hd κ ψ 1 M) :
    ∃ r : ℕ, (abelianConductor K M).finitePart ∣ span {((N * p : ℕ) : 𝓞 K)} ^ r := by
  have h0 := mul_ne_zero (NeZero.ne N) (Fact.out (p := p.Prime)).ne_zero
  let A := abelianConductor K M
  have hc : ∃ r : ℕ, absNorm A.finitePart ∣ (N * p) ^ r := by
    refine (Nat.exists_dvd_pow_iff (NeZero.ne _) h0).mpr ?_
    intro ℓ hℓ
    obtain ⟨hℓ, hdvd, _⟩ := Nat.mem_primeFactors.mp hℓ
    refine Nat.mem_primeFactors.mpr ⟨hℓ, ?_, h0⟩
    by_cases h : ℓ ∣ N
    · exact dvd_mul_of_dvd_left h p
    have e : ℓ = p := by
      by_contra e
      exact not_dvd_conductor_of_cmFrobenius hd κ hg M one_pos hM hℓ h e hdvd
    exact e ▸ dvd_mul_left _ _
  obtain ⟨r, hr⟩ := hc
  refine ⟨r, Ideal.dvd_iff_le.mpr ?_⟩
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow]
  exact (A.finitePart.span_singleton_le_iff_mem).mpr
    (A.finitePart.mem_of_dvd (Nat.cast_dvd_cast hr) (absNorm_mem A.finitePart))

/-- Uniform finite-precision reciprocity. The finite part of the one
residual field serves for every ε, and the labels do not change with ε.
No choice of split Tate prime or local ordinarity hypothesis is needed. -/
theorem principalValue_congr_uniform (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p)
    (hM : CutsOut hd κ ψ 1 M) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ a c : 𝓞 K,
      a ≠ 0 → span {a} ⊔ span {((N * D * p : ℕ) : 𝓞 K)} = ⊤ →
      c ≠ 0 → span {c} ⊔ span {((N * D * p : ℕ) : 𝓞 K)} = ⊤ →
      a - c ∈ (abelianConductor K M).finitePart * span {(p : 𝓞 K)} ^ m →
      ‖principalValue hd κ ι ψ (frobLabels K) a - principalValue hd κ ι ψ (frobLabels K) c‖ ≤ ε := by
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D : ℤ)).natAbs
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  obtain ⟨L,hfin,hab,π,_,hπ,hfix,hq⟩ := exists_cm_character_field hd κ hK hD hg.continuous hε
  have : NumberField L := NumberField.of_module_finite K L
  let C := (abelianConductor K M).finitePart
  let b := span {((N * D * p : ℕ) : 𝓞 K)}
  let I := span {(p : 𝓞 K)}
  obtain ⟨m,hm⟩ := conductor_dvd_residual_mul_pow hd κ hg hK hD hpN hε hM hfix
  have hi : C * I ^ m ≠ ⊥ := mul_ne_zero (abelianConductor K M).finitePart_ne_zero
    (pow_ne_zero _ (span_singleton_eq_bot.not.mpr
      (Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero)))
  have ha : IsAdmissibleModulus K L (Modulus.ofIdeal (C * I ^ m) hi) := by
    apply (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr
    exact Modulus.dvd_iff.mpr ⟨hm, by rw [Modulus.infinitePart_eq_empty]; simp⟩
  have hb : b ≤ I := Ideal.span_singleton_le_span_singleton.mpr
    (Nat.cast_dvd_cast (dvd_mul_left p (N * D)))
  have hv := labelled_frobeniusLifts hd κ hK hD N ι ψ π hπ
  have hv' : FrobeniusLifts (b * C) π ψ ι (weight hd κ ι ψ (frobLabels K)) := by
    intro R hr hr0 h
    exact hv R hr hr0 (top_unique (h.ge.trans (sup_le_sup_left Ideal.mul_le_left _)))
  obtain ⟨r,hr⟩ := conductor_dvd_power hd κ hg hM
  have hb0 : b ≤ span {((N * p : ℕ) : 𝓞 K)} :=
    Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast
      (mul_dvd_mul (dvd_mul_right N D) (dvd_refl p)))
  have hr' := hr.trans (Ideal.dvd_iff_le.mpr (Ideal.pow_right_mono hb0 r))
  have hb' (J : Ideal (𝓞 K)) (h : J ⊔ b = ⊤) : J ⊔ (b * C) = ⊤ := by
    have hc := Ideal.isCoprime_iff_sup_eq.mpr h
    exact Ideal.isCoprime_iff_sup_eq.mp
      (hc.mul_right (hc.pow_right.of_isCoprime_of_dvd_right hr'))
  exact ⟨m, fun a c ha0 hab hc0 hcb hac ↦ hv'.congr Ideal.mul_le_right
    (Ideal.mul_le_left.trans hb) hi ha (fun s t h ↦ ((hq s t).mp h).le)
    a c ha0 (hb' _ hab) hc0 (hb' _ hcb) hac⟩

/-- For every sufficiently large Tate prime, a single power of N
works at every precision for the same choice of labels. -/
theorem principalValue_congr_fixed_power (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p) :
    ∃ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ a c : 𝓞 K,
      a ≠ 0 → span {a} ⊔ span {((N * D * p : ℕ) : 𝓞 K)} = ⊤ →
      c ≠ 0 → span {c} ⊔ span {((N * D * p : ℕ) : 𝓞 K)} = ⊤ →
      a - c ∈ span {(N : 𝓞 K)} ^ r * span {(p : 𝓞 K)} ^ m →
      ‖principalValue hd κ ι ψ (frobLabels K) a - principalValue hd κ ι ψ (frobLabels K) c‖ ≤ ε := by
  obtain ⟨M,hfin,hab,_,_,_,hM,_⟩ :=
    exists_cm_character_field hd κ hK hD hg.continuous (show (0 : ℝ) < 1 by norm_num)
  have : NumberField M := NumberField.of_module_finite K M
  obtain ⟨r, hr⟩ := conductor_dvd_power hd κ hg hM
  rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, mul_pow] at hr
  refine ⟨r, fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := principalValue_congr_uniform hd κ hg hK hD hpN hM hε
  refine ⟨r + m, fun a c ha0 hab hc0 hcb hac ↦ hm a c ha0 hab hc0 hcb ?_⟩
  rw [pow_add, ← mul_assoc] at hac
  exact Ideal.dvd_iff_le.mp (mul_dvd_mul_right hr _) hac

#print axioms principalValue_congr_fixed_power
#print axioms conductor_dvd_residual_mul_pow
#print axioms principalValue_congr_uniform
#print axioms CutsOut.le
#print axioms CutsOut.conductor_dvd
#print axioms norm_factorization_eq_residual
#print axioms exponent_le_residual_away
#print axioms exponent_eq_residual_away

end Ribet
end
end Paper60.OggPort
