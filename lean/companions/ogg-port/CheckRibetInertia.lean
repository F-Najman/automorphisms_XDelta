import CheckRibetTate
import Theorems.Thm_ValuationSubring_exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom
import Paper60.CMBridgeWork.RibetRamification
import Paper60.CMBridgeWork.RibetField

/-! # Inertia of the quadratic field of a CM newform -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField

namespace Ribet

variable {N D : ℕ} [NeZero N] {g : Newform N 2}

section
variable (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)

/-- By varying the Tate prime, the discriminant character is unramified
at every prime outside the newform level, including the prime 2. -/
theorem inertia_le_sign (hg : HasCMBy g D) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hN : ¬ ℓ ∣ N) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ) :
    A.inertiaSubgroupIn ℚ ≤ (cmSign hd κ).ker := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (ℓ+1)
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨ι,ψ,hψ⟩ := exists_cmFrobenius_equiv hd κ g p hg
  exact hψ.sign_unramified ℓ hℓ hN (by omega) A hA

local instance (F : IntermediateField ℚ ℚbar) [FiniteDimensional ℚ F] : NumberField F :=
  NumberField.of_module_finite ℚ F

include hd κ in
theorem unramified_field (hg : HasCMBy g D)
    (F : IntermediateField ℚ ℚbar) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    (z : F) (hz : z^2 = ((-(D : ℤ)) : F))
    (hgen : ∀ t : F ≃ₐ[ℚ] F, t z = z → t = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : ¬ ℓ ∣ N) :
    ¬ (ℓ : ℤ) ∣ discr F := by
  obtain ⟨A,s,hA,_⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ,hℓ⟩
  obtain ⟨Q,hQ,_,hℓQ,_,_,he,_⟩ :=
    ValuationSubring.exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom F A hℓ hA
  apply not_dvd_discr_of_trivial_inertia hℓ Q hQ hℓQ
  rw [← he]
  apply bot_unique
  rintro _ ⟨t,ht,rfl⟩
  apply Subgroup.mem_bot.mpr
  apply hgen
  apply (algebraMap F ℚbar).injective
  change algebraMap F ℚbar (t.restrictNormal F z) = _
  rw [AlgEquiv.restrictNormal_commutes]
  have hz' : (algebraMap F ℚbar z)^2 = ((-(D : ℤ)) : ℚbar) := by
    simpa using congrArg (algebraMap F ℚbar) hz
  exact (mem_cmSign_ker_iff hd κ (z := algebraMap F ℚbar z) (by simpa using hz') t).mp (inertia_le_sign hd κ hg hℓ hN A hA ht)

#print axioms inertia_le_sign
#print axioms unramified_field

end

/-- Every prime dividing the absolute discriminant divides the level. -/
theorem dvd_level_of_dvd_discr {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hg : HasCMBy g D) {ℓ : ℕ} (hℓ : ℓ.Prime) (hlD : ℓ ∣ D) : ℓ ∣ N := by
  have h : Int.IsFundamentalDiscr (-(D : ℤ)) := hD ▸ isFundamentalDiscr_discr hK
  have : NeZero (-(D : ℤ)).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (hD ▸ discr_ne_zero K)⟩
  let i := IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (-(D : ℤ)).natAbs ℚ) (M := ℚbar)
  obtain ⟨F,_,_,he,z,hz,hgen⟩ := exists_quadratic_subfield hK hD
  by_contra hn
  apply unramified_field h i hg F z hz hgen hℓ hn
  rw [he,dvd_neg,Int.natCast_dvd_natCast]
  exact hlD

#print axioms dvd_level_of_dvd_discr

/-- The odd part of the predicted discriminant factor is forced.
The possible loss at 2 in this bound is at most a factor of four. -/
theorem discr_dvd_four_mul_level {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hg : HasCMBy g D) : D ∣ 4 * N := by
  have hd : Int.IsFundamentalDiscr (-(D : ℤ)) := hD ▸ isFundamentalDiscr_discr hK
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun q k hq hk ↦ ?_
  by_cases hk0 : k = 0
  · simp [hk0]
  have hqD : q ∣ D := (dvd_pow_self _ hk0).trans hk
  have hqN := dvd_level_of_dvd_discr hK hD hg hq hqD
  rcases hq.eq_two_or_odd with rfl | ho
  · have hb : k ≤ 3 := by
      by_contra! h
      obtain ⟨x,hx⟩ := (pow_dvd_pow 2 (show 4 ≤ k by omega)).trans hk
      have he : -(D : ℤ) = 4 * (4 * -(x : ℤ)) := by rw [hx]; push_cast; ring
      exact (hd.2.1 _ he).1 (dvd_mul_right _ _)
    exact (pow_dvd_pow 2 hb).trans (show 4 * 2 ∣ 4 * N from Nat.mul_dvd_mul_left _ hqN)
  · have hk1 : k = 1 := by
      by_contra hn
      have hh := (pow_dvd_pow q (show 2 ≤ k by omega)).trans hk
      apply hd.2.2 q hq (Nat.odd_iff.mpr ho)
      rw [dvd_neg]
      exact_mod_cast hh
    rw [hk1,pow_one]
    exact hqN.trans (dvd_mul_left _ _)

/-- The discriminant itself divides the newform level when it is odd. -/
theorem odd_discr_dvd_level {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hg : HasCMBy g D) (ho : Odd D) : D ∣ N :=
  ((Nat.coprime_two_right.mpr ho).pow_right 2).dvd_of_dvd_mul_left
    (discr_dvd_four_mul_level hK hD hg)

#print axioms discr_dvd_four_mul_level
#print axioms odd_discr_dvd_level

end Ribet
end
end Paper60.OggPort
