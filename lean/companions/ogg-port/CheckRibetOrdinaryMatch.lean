import CheckRibetUnbounded
import CheckRibetInertiaOrdinary
import Paper60.CMBridgeWork.ThetaExponents

/-! # The unbounded converse from one ordinary split Tate prime

The true level divides the calculated level. In this construction the
two levels have the same prime support. Only equality of their exponents
at primes of nonsquarefree calculated levels remains after ordinarity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 NumberField Ideal CMThetaForms TauCeti
open TauCeti.ClassFieldTheory
open scoped NumberField Classical ModularForm

noncomputable section

namespace Ribet

local notation "ℚbar" => AlgebraicClosure ℚ

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime]

variable {ι : ℂ ≃+* PadicAlgCl p} {g : Newform N 2}

open scoped Nat

/-- The expected and actual levels have the same prime support.
The assertion is conditional only on the ordinary split prime. -/
theorem existsUnique_match_of_ordinary (σ : K →+* ℂ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hcm : HasCMBy g D) (hlarge : N ^ 2 < p)
    (hc : p.Coprime (N * D)) (hs : kroneckerSym (-(D : ℤ)) p = 1)
    (ho : OrdinaryTate g p ι.toRingHom) :
    ∃! x : PrimChar K σ, x.1 ≠ ⊥ ∧ MatchesAway g x.2.val ∧
      N ∣ D * absNorm x.1 ∧ ∃ m : ℕ, D * absNorm x.1 ∣ N ^ m := by
  let hd : Int.IsFundamentalDiscr (-(D : ℤ)) :=
    hD ▸ Multiquadratic.isFundamentalDiscr_discr hK
  let : NeZero (-(D : ℤ)).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (hD ▸ discr_ne_zero K)⟩
  let κ := IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (-(D : ℤ)).natAbs ℚ) (M := ℚbar)
  let e := IsAlgClosed.lift (R := ℚ) (S := K) (M := ℚbar)
  let : Algebra K ℚbar := e.toAlgebra
  have : IsScalarTower ℚ K ℚbar := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  obtain ⟨P,Q,hpair,ht⟩ := exists_controlled_pair ι σ hK hD hs
  have hm : (p : 𝓞 K) ∈ Q := (Q.span_singleton_le_iff_mem).mp
    (hpair.2.2.2.2.2.le.trans Ideal.mul_le_right)
  obtain ⟨ψ,hg,hu⟩ := exists_cmFrobenius_of_ordinary hd κ hK hD hcm hpair.2.1 hm ho
  obtain ⟨R,hfin,hab,_,_,_,hR,_⟩ :=
    exists_cm_character_field hd κ hK hD hg.continuous (show (0 : ℝ) < 1 by norm_num)
  have : NumberField R := NumberField.of_module_finite K R
  obtain ⟨x,⟨hf,he⟩,_⟩ := existsUnique_match_of_opposite hd κ hg hK hD hlarge hc hpair ht hu hR
  have hf0 : x.1 ≠ ⊥ := absNorm_eq_zero_iff.not.mp
    (ne_zero_of_dvd_ne_zero (Nat.ordCompl_pos p (NeZero.ne _)).ne' hf)
  refine ⟨x,⟨hf0,he,he.level_dvd hK hD hf0,?_⟩,fun y hy =>
    hy.2.1.unique_character hK hD hy.1 hf0 he⟩
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D:ℤ)).natAbs
  refine (Nat.exists_dvd_pow_iff (mul_ne_zero hD0 (absNorm_eq_zero_iff.not.mpr hf0))
    (NeZero.ne N)).mpr ?_
  intro ℓ hℓ
  obtain ⟨hl,hdvd,_⟩ := Nat.mem_primeFactors.mp hℓ
  refine Nat.mem_primeFactors.mpr ⟨hl,?_,NeZero.ne N⟩
  rcases hl.dvd_mul.mp hdvd with h | h
  · exact dvd_level_of_dvd_discr hK hD hcm hl h
  · have hm := h.trans hf
    have hlp : ℓ ≠ p := fun e => Nat.not_dvd_ordCompl (Fact.out (p := p.Prime)) (NeZero.ne _)
      (e ▸ hm)
    by_contra ht
    exact not_dvd_conductor_of_cmFrobenius hd κ hg R one_pos hR hl ht hlp
      (hm.trans (Nat.ordCompl_dvd _ _))

/-- A single auxiliary prime for each form. No comparison at bad primes
is included in this hypothesis. -/
def OrdinaryInput : Prop :=
  ∀ (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ (N : ℕ+) (g : Newform N 2), HasCMBy g D →
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p),
      (N : ℕ) ^ 2 < p ∧ p.Coprime (N * D) ∧ kroneckerSym (-(D : ℤ)) p = 1 ∧
      OrdinaryTate g p ι.toRingHom

theorem OrdinaryInput.away (h : OrdinaryInput) : RibetAway := by
  intro K _ _ σ D hK hD N g hcm
  obtain ⟨p,hp,ι,hb,hc,hs,ho⟩ := h D
    (hD ▸ Multiquadratic.isFundamentalDiscr_discr hK) N g hcm
  obtain ⟨x,⟨hx,hg,_⟩,_⟩ := existsUnique_match_of_ordinary σ hK hD hcm hb hc hs ho
  exact ⟨x,hx,hg⟩

theorem OrdinaryInput.reciprocity_iff (h : OrdinaryInput) :
    Reciprocity ↔ ThetaModularity :=
  reciprocity_iff_modulus.trans (ribetModulus_iff_away_and_modularity.trans
    (and_iff_right h.away))

/-- Once one ordinary split prime is available, the only possible loss
of level is a drop in the exponent at a prime dividing the true level
whose square divides the predicted level. The nebentypus rules out all
but the shared factors and drops under restriction to rational integers. -/
def RepeatedExponents : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (N : ℕ+) (g : Newform N 2) (x : PrimChar K σ), x.1 ≠ ⊥ →
      MatchesAway g x.2.val →
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (N : ℕ) → ℓ ^ 2 ∣ D * absNorm x.1 →
        ((ℓ ∣ D ∧ ℓ ∣ absNorm x.1) ∨
          (finiteRestriction (part x.2.val)).conductor.factorization ℓ <
            (absNorm x.1).factorization ℓ) →
        (D * absNorm x.1).factorization ℓ ≤ (N : ℕ).factorization ℓ

theorem OrdinaryInput.reciprocity_iff_repeated (h : OrdinaryInput) :
    Reciprocity ↔ RepeatedExponents := by
  rw [reciprocity_iff_modulus]
  constructor
  · intro hm K _ _ σ D hK hD N g x hx hg ℓ _ _ _ _
    have he := Nat.dvd_antisymm (hg.level_dvd hK hD hx)
      (hg.expectedLevel_dvd hm.divisibility hK hD hx)
    rw [← he]
  · intro hb K _ _ σ D hK hD N g hcm
    obtain ⟨p,hp,ι,hb',hc,hs,ho⟩ := h D
      (hD ▸ Multiquadratic.isFundamentalDiscr_discr hK) N g hcm
    obtain ⟨x,⟨hx,hg,_,m,hm⟩,_⟩ := existsUnique_match_of_ordinary σ hK hD hcm hb' hc hs ho
    have hN := NeZero.ne (N : ℕ)
    have hM := ne_zero_of_dvd_ne_zero (pow_ne_zero m hN) hm
    refine ⟨x.1,x.2.val,(Nat.factorization_le_iff_dvd hM hN).mp ?_,hg⟩
    intro ℓ
    by_cases hℓ : ℓ.Prime
    · by_cases hd : ℓ ∣ D * absNorm x.1
      · have hdN := hℓ.dvd_of_dvd_pow (hd.trans hm)
        by_cases he : ℓ ^ 2 ∣ D * absNorm x.1
        · exact le_of_not_gt fun hlt => hlt.not_ge (hb K σ D hK hD N g x hx hg ℓ hℓ hdN he
            (hg.of_exponent_lt hK hD hx hlt))
        rw [hℓ.pow_dvd_iff_le_factorization hM] at he
        have h1 := (hℓ.dvd_iff_one_le_factorization hN).mp hdN
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ hℓ]
    exact Nat.zero_le _

theorem OrdinaryInput.count (h : OrdinaryInput) (he : RepeatedExponents) :
    DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_modulus (h.reciprocity_iff_repeated.mpr he).modulus

#print axioms OrdinaryInput.reciprocity_iff_repeated
#print axioms OrdinaryInput.count
#print axioms existsUnique_match_of_ordinary
#print axioms OrdinaryInput.away
#print axioms OrdinaryInput.reciprocity_iff

end Ribet
end
end Paper60.OggPort
