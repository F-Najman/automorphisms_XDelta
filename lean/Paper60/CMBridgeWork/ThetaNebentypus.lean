import Paper60.CMBridgeWork.FiniteNebentypus
import TauCeti.NumberTheory.ModularForms.Newforms.Fields

/-! # The nebentypus in Proposition 6.1

The normalized newform recurrence at `p²` recovers the nebentypus at each prime
outside the level. The corresponding theta coefficient identity then determines
the finite character on every unit class.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open scoped NumberField
open UpperHalfPlane

/-- Agreement of the local Euler factors at all but finitely many good
primes, expressed by the two coefficients of indices p and p². -/
def MatchesAway {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {M : ℕ} [NeZero M] (g : Newform M 2)
    (ξ : HeckeChar K σ f) : Prop :=
  ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p.Coprime M → p ∉ S →
    (qExpansion 1 g.toCuspForm).coeff p = thetaCoeff ξ p ∧
    (qExpansion 1 g.toCuspForm).coeff (p ^ 2) = thetaCoeff ξ (p ^ 2)

theorem matchesAway_of_isThetaOf {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {M : ℕ} [NeZero M] {g : Newform M 2}
    {ξ : HeckeChar K σ f} (h : IsThetaOf g ξ) : MatchesAway g ξ :=
  ⟨∅, fun p hp _ _ ↦ ⟨h ⟨p,hp.pos⟩, h ⟨p^2,pow_pos hp.pos _⟩⟩⟩

/-- The good-prime theta coefficient relation gives the nebentypus at a level
divisible by `D * absNorm x.1` of a weight-two newform matching the theta series of `x` away from a finite set. -/
theorem thetaInduces_of_prime_thetaCoeff {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {D : ℕ} (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (x : PrimChar K σ) (M : ℕ+) (g : Newform (M : ℕ) 2)
    (hlev : D * absNorm x.1 ∣ (M : ℕ)) (hg : MatchesAway g x.2.1)
    (hrec : ∀ p : ℕ, p.Prime → ¬ p ∣ (M : ℕ) →
      thetaCoeff x.2.1 p ^ 2 - thetaCoeff x.2.1 (p ^ 2) =
        (kroneckerSym (-(D : ℤ)) p : ℂ) * x.2.1.toFun (span {(p : 𝓞 K)})) :
    ThetaInduces x.2.1 D M g.χ := by
  have hD : Int.IsFundamentalDiscr (-(D : ℤ)) := hd ▸ Multiquadratic.isFundamentalDiscr_discr hK
  have hnorm : absNorm x.1 ∣ (M : ℕ) := dvd_of_mul_left_dvd hlev
  have hDdvd : D ∣ (M : ℕ) := dvd_of_mul_right_dvd hlev
  apply (theta_iff x.2.1 hnorm hD hDdvd g.χ).mpr
  apply MonoidHom.ext
  intro u
  obtain ⟨S, hS⟩ := hg
  obtain ⟨p, ⟨hp, hpu⟩, hpS⟩ :=
    (Nat.infinite_setOfPred_prime_and_eq_mod u.isUnit).exists_notMem_finset S
  have hpM : Nat.Coprime p M := (ZMod.isUnit_iff_coprime p M).mp (hpu ▸ u.isUnit)
  have hup : ZMod.unitOfCoprime p hpM = u := Units.ext (by simpa using hpu)
  have hpz : ((p : ℤ) : ZMod (M : ℕ)) = u.val := by exact_mod_cast hpu
  have hchar := TauCeti.char_prime_eq_coeff g hp hpM
  obtain ⟨hcoeff1,hcoeff2⟩ := hS p hp hpM hpS
  rw [hup, hcoeff1, hcoeff2, ← pow_two, hrec p hp (hp.coprime_iff_not_dvd.mp hpM)] at hchar
  norm_num at hchar
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpchar := (eq_div_iff hp0).mp hchar
  have hpart := part_mul_span x.2.1 hnorm u (p : ℤ) hpz
  have heps := eps_apply hD hDdvd u (p : ℤ) hpz
  simp only [Int.cast_natCast] at hpart
  rw [MonoidHom.comp_apply, MonoidHom.div_apply, eq_div_iff_mul_eq']
  apply Units.ext
  rw [Units.val_mul]
  apply mul_right_cancel₀ hp0
  calc
    (part x.2.1 (integers hnorm u) : ℂ) * (g.χ u : ℂ) * p =
        (g.χ u : ℂ) * p * (part x.2.1 (integers hnorm u) : ℂ) := by ring
    _ = ((DimensionBridge.epsChar M D).toUnitHom u : ℂ) * p := by
      rw [hpchar, heps, mul_assoc, mul_comm (x.2.1.toFun (span {(p : 𝓞 K)})), hpart]

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaInduces_of_prime_thetaCoeff
