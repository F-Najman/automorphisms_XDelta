import CheckRibetQuotient
import CheckRibetFrobenius
import CheckRibetGoodConductor
import Paper60.CMBridgeWork.RaySupport

/-! # Ray congruences and the two local conditions at the bad primes

For the actual CM character, the principal products with the labels
chosen by the arithmetic Frobenius centres are continuous in the
Np-adic topology. To recover the exact ray identity with the desired
level we isolate two further conditions on the finite character fields. -/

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
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2} {σ : K →+* ℂ}

omit [IsScalarTower ℚ K ℚbar] in
/-- Good rational primes do not occur in the conductor norm of any finite
extension cut out by the Tate character. -/
theorem not_dvd_conductor_of_cmFrobenius (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (L : IntermediateField K ℚbar) [NumberField L] [IsAbelianGalois K L]
    {ε : ℝ} (hε : 0 < ε) (hcut : CutsOut hd κ ψ ε L)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : ¬ ℓ ∣ N) (hp : ℓ ≠ p) :
    ¬ ℓ ∣ absNorm (abelianConductor K L).finitePart :=
  not_dvd_conductor_of_not_dvd_discr hℓ
    (not_dvd_discr_of_cmFrobenius hg L (hcut.fixed hd κ hε) ℓ hℓ hN hp)

/-- Unconditional finite-precision reciprocity for general generators.
The same labelling works at every precision, including at a nonsplit
Tate prime. The modulus may still grow at every prime dividing Np. -/
theorem principalValue_congr (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ a c : 𝓞 K,
      a ≠ 0 → span {a} ⊔ span {((N * D * p : ℕ) : 𝓞 K)} = ⊤ →
      c ≠ 0 → span {c} ⊔ span {((N * D * p : ℕ) : 𝓞 K)} = ⊤ →
      a - c ∈ span {((N * p : ℕ) : 𝓞 K)} ^ m →
      ‖principalValue hd κ ι ψ (frobLabels K) a - principalValue hd κ ι ψ (frobLabels K) c‖ ≤ ε := by
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D : ℤ)).natAbs
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  obtain ⟨L,hfin,hab,π,_,hπ,hfix,hq⟩ := exists_cm_character_field hd κ hK hD hg.continuous hε
  have : NumberField L := NumberField.of_module_finite K L
  let C := abelianConductor K L
  let I := span {((N * p : ℕ) : 𝓞 K)}
  have hNp : N * p ≠ 0 := mul_ne_zero (NeZero.ne N) (Fact.out (p := p.Prime)).ne_zero
  have hc : ∃ m : ℕ, absNorm C.finitePart ∣ (N * p) ^ m := by
    refine (Nat.exists_dvd_pow_iff (NeZero.ne _) hNp).mpr ?_
    intro ℓ hℓ
    obtain ⟨hℓ, hdvd, _⟩ := Nat.mem_primeFactors.mp hℓ
    refine Nat.mem_primeFactors.mpr ⟨hℓ, ?_, hNp⟩
    by_cases h : ℓ ∣ N
    · exact dvd_mul_of_dvd_left h p
    have e : ℓ = p := by
      by_contra e
      exact not_dvd_conductor_of_cmFrobenius hd κ hg L hε hfix hℓ h e hdvd
    exact e ▸ dvd_mul_left _ _
  obtain ⟨m, hm⟩ := hc
  have hi : (1 : Ideal (𝓞 K)) * I ^ m ≠ ⊥ :=
    mul_ne_zero one_ne_zero (pow_ne_zero m (span_singleton_eq_bot.not.mpr
      (Nat.cast_ne_zero.mpr hNp)))
  have ha : IsAdmissibleModulus K L (Modulus.ofIdeal (1 * I ^ m) hi) := by
    apply (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr
    apply Modulus.dvd_iff.mpr
    refine ⟨?_, by rw [Modulus.infinitePart_eq_empty]; simp⟩
    rw [Modulus.ofIdeal_finitePart, one_mul, Ideal.dvd_iff_le]
    unfold I
    rw [Ideal.span_singleton_pow, ← Nat.cast_pow]
    exact (C.finitePart.span_singleton_le_iff_mem).mpr
      (C.finitePart.mem_of_dvd (Nat.cast_dvd_cast hm) (absNorm_mem C.finitePart))
  have hb : span {((N * D * p : ℕ) : 𝓞 K)} ≤ I :=
    Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast
      (mul_dvd_mul (dvd_mul_right N D) (dvd_refl p)))
  have hv := labelled_frobeniusLifts hd κ hK hD N ι ψ π hπ
  exact ⟨m, fun a c ha0 hab hc0 hcb hac ↦ hv.congr
    (by rw [Ideal.one_eq_top]; exact le_top) hb hi ha
    (fun s t h ↦ ((hq s t).mp h).le) a c ha0 hab hc0 hcb (by rwa [one_mul])⟩

/-- At the split Tate prime, the extension at every precision is required
to be unramified at the side opposite the embedding into the p-adic field. -/
def UnramifiedOpposite (ψ : U →* kˣ) (Q : Ideal (𝓞 K)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (L : IntermediateField K ℚbar) [FiniteDimensional K L]
    [NumberField L] [IsAbelianGalois K L], CutsOut hd κ ψ ε L →
    ∀ (W : Ideal (𝓞 L)) (_ : W.IsPrime), W.LiesOver Q → Algebra.IsUnramifiedAt (𝓞 K) W

/-- The remaining exponent bound is required only at primes dividing N.
It concerns the finite extension cut out at each precision. -/
def BadPrimeBound (K : Type) [Field K] [NumberField K] [Algebra K ℚbar]
    (N : ℕ) (ψ : U →* kˣ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (L : IntermediateField K ℚbar) [FiniteDimensional K L]
    [NumberField L] [IsAbelianGalois K L], CutsOut hd κ ψ ε L →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N →
      D.factorization ℓ + (absNorm (abelianConductor K L).finitePart).factorization ℓ ≤
        N.factorization ℓ

/-- The two remaining local inputs imply the original global ray bound.
Good primes, the finite extensions, the split labels, the principal
identity and the removal of the Tate prime are supplied by the proof. -/
theorem rayBound_of_local (hg : CMFrobenius hd κ g p ι.toRingHom ψ) (hcm : HasCMBy g D)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hpN : p.Coprime (N * D)) {P Q : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (hu : UnramifiedOpposite hd κ ψ Q) (hb : BadPrimeBound hd κ K N ψ) :
    RayBound σ hd κ N ι ψ := by
  refine rayBound_of_finiteArtin hd κ hg hK hD hpN hs ht (fun ε hε ↦
    finiteArtinAt_of_conductor hd κ hK hD hg hε ?_ ?_)
  · intro L _ _ _ hcut
    have hQ := hs.2.1
    have hQ0 := absNorm_eq_zero_iff.not.mp
      (hs.2.2.2.2.1.trans_ne (Fact.out (p := p.Prime)).ne_zero)
    constructor
    · have := hQ.isMaximal hQ0
      obtain ⟨W, hW, hWQ⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 L)))
      exact (not_dvd_conductor_iff_unramified hQ hQ0 W).mpr
        (hu ε hε L hcut W hW hWQ)
    · intro ℓ hℓ hℓp
      by_cases hN : ℓ ∣ N
      · exact hb ε hε L hcut ℓ hℓ hN
      have hℓD : ¬ ℓ ∣ D := mt (dvd_level_of_dvd_discr hK hD hcm hℓ) hN
      have hc := not_dvd_conductor_of_cmFrobenius hd κ hg L hε hcut hℓ hN hℓp
      rw [Nat.factorization_eq_zero_of_not_dvd hℓD, Nat.factorization_eq_zero_of_not_dvd hc,
        zero_add]
      exact Nat.zero_le _
  · intro L _ _ _ π hπ
    exact exists_frobeniusLifts hd κ hK hD N ι ψ π hπ

#print axioms not_dvd_conductor_of_cmFrobenius
#print axioms principalValue_congr
#print axioms rayBound_of_local

end Ribet
end
end Paper60.OggPort
