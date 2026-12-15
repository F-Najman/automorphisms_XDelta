import CheckLevel63HeckeGeneric
import CheckLevel63HeckeComparison

/-! A faithful representation of the compact analytic automorphism group
on the arithmetic rational Tate space at every level of genus at least two.

The native Frobenius relation is D F² − H F + ℓ = 0.  With the operator
D F, the diamond has moved to the constant term. Conjugation on the
automorphism group must be twisted by that same diamond. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.OggPort.TateRealization

open ModularCurve AlgebraicCurve Paper60.OggHecke Paper60.OggHecke.TateComparison
open scoped TensorProduct
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime]
  (ι : Qb →ₐ[ℚ] ℂ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
  (σ : Qb ≃ₐ[ℚ] Qb)
local notation "V" => ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "U" => Analytic.Aut (gammaDelta N Δ)
local notation "e" => fourierAutEquiv N Δ ι hg

def rep : U →* Module.End ℚ_[p] V :=
  (fourierAutTate N Δ p).comp (e).symm.toMonoidHom

theorem faithful : Function.Injective (rep N Δ p ι hg) :=
  (fourierAutTate_injective N Δ p hg).comp (e).symm.injective

abbrev op (j : CohCarrier.Gen N ∅) : Module.End ℚ_[p] V :=
  (tateGenOpH N Δ ∅ p j).baseChange ℚ_[p]

theorem rep_diamond (d : (ZMod N)ˣ) :
    rep N Δ p ι hg (e (diamondAutHBar N Δ d)) = op N Δ p (.dia d) := by
  change fourierAutTate N Δ p ((e).symm (e _)) = _
  rw [MulEquiv.symm_apply_apply]
  exact fourierAutTate_diamond N Δ p d

abbrev frob : Module.End ℚ_[p] V := (JH.tateGaloisRep N Δ p σ).baseChange ℚ_[p]

theorem frob_commutes (j : CohCarrier.Gen N ∅) : Commute (frob N Δ p σ) (op N Δ p j) := by
  have hc : Commute (JH.tateGaloisRep N Δ p σ) (tateGenOpH N Δ ∅ p j) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext i
    exact galois_smul_genOpH_comm N Δ ∅ σ j ((x : ℕ → JH N Δ) i)
  exact hc.map (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (TateModule p (JH N Δ)))

def twistedAction (d : (ZMod N)ˣ) : U ≃* U :=
  (e).symm.trans ((arithmeticAutGaloisConjEquiv N Δ σ).trans
    ((MulAut.conj (diamondAutHBar N Δ d)).trans e))

theorem equivariant (d : (ZMod N)ˣ) (g : U) :
    (op N Δ p (.dia d) * frob N Δ p σ) * rep N Δ p ι hg g =
      rep N Δ p ι hg (twistedAction N Δ ι hg σ d g) * (op N Δ p (.dia d) * frob N Δ p σ) := by
  let r := fourierAutTate N Δ p
  let a := diamondAutHBar N Δ d
  let τ := arithmeticAutGaloisConjEquiv N Δ σ
  change (r a * frob N Δ p σ) * r ((e).symm g) =
    r ((e).symm (e (a * τ ((e).symm g) * a⁻¹))) * (r a * frob N Δ p σ)
  have he : frob N Δ p σ * r ((e).symm g) = r (τ ((e).symm g)) * frob N Δ p σ :=
    fourierAutTate_galois N Δ p σ _
  rw [MulEquiv.symm_apply_apply, mul_assoc, he, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, inv_mul_cancel_right]

variable {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hgood : ¬ ℓ ∣ N)
local notation "u" => ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hgood)
local notation "t" => CohCarrier.Gen.T ℓ hℓ (by simp : ℓ ∉ (∅ : Set ℕ)) hgood
local notation "F" => frob N Δ p σ
local notation "D" => op N Δ p (CohCarrier.Gen.dia u)
local notation "H" => op N Δ p t

open MvPolynomial in
/-- Simultaneous integral identities for all diamonds and the good Hecke
operator transfer to the rational Tate module. -/
theorem exists_eval :
    ∃ r : MvPolynomial (GoodHeckeGen N ∅) ℤ →+* Module.End ℚ_[p] V,
      r (X (.inl ⟨ℓ, hℓ, hgood, by simp⟩)) = H ∧
      (∀ d : (ZMod N)ˣ, r (X (.inr d)) = op N Δ p (.dia d)) ∧
      ∀ f, cuspHeckeEval N Δ ∅ f = 0 → r f = 0 := by
  obtain ⟨r, hr, hk⟩ := exists_tateHeckeEval N Δ ∅ p (heckeDiamondInputsHAll N Δ)
  let a := (TateHeckeAlgebra N Δ ∅ p).val.toRingHom
  refine ⟨a.comp r, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, hr]; rfl
  · intro d
    rw [RingHom.comp_apply, hr]; rfl
  · intro f hf
    rw [RingHom.comp_apply, (hk f).mpr hf, map_zero]

theorem hecke_diamond : Commute H D := by
  obtain ⟨r, hr, hd, _⟩ := exists_eval N Δ p hℓ hgood
  rw [← hr, ← hd]
  exact (Commute.all _ _).map r

theorem quadratic (hp : ℓ ≠ p) (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ)
    (hσ : A.IsFrobeniusAt σ ℓ) :
    D * F ^ 2 - H * F + (ℓ : Module.End ℚ_[p] V) = 0 := by
  let f := JH.tateGaloisRep N Δ p σ
  have eq : tateGenOpH N Δ ∅ p (.dia u) * f ^ 2 + ℓ = tateGenOpH N Δ ∅ p t * f := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.add_apply, natCast_apply_eq_smul, pow_two]
    have h := frobeniusQuadratic_tateModule_jH N p Δ ∅ hℓ (by simp) hgood hp A hA σ hσ x
    apply Subtype.ext
    funext j
    have hj := congrArg (fun y : TateModule p (JH N Δ) => (y : ℕ → JH N Δ) j) h
    change ((tateGenOpH N Δ ∅ p (.dia u) (f (f x)) : ℕ → JH N Δ) j) -
      ((tateGenOpH N Δ ∅ p t (f x) : ℕ → JH N Δ) j) +
      ℓ • (x : ℕ → JH N Δ) j = 0 at hj
    rw [sub_add_eq_add_sub, sub_eq_zero] at hj
    exact hj
  rw [sub_add_eq_add_sub, sub_eq_zero]
  have he := congrArg (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (TateModule p (JH N Δ))) eq
  rw [map_add, map_mul, map_mul, map_pow, map_natCast] at he
  exact he

theorem twisted_quadratic (hp : ℓ ≠ p) (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ)
    (hσ : A.IsFrobeniusAt σ ℓ) :
    (D * F) ^ 2 - H * (D * F) + (ℓ : Module.End ℚ_[p] V) * D = 0 := by
  have h := congrArg (D * ·) (quadratic N Δ p σ hℓ hgood hp A hA hσ)
  rw [mul_add, mul_sub, mul_zero, ← mul_assoc, ← mul_assoc,
    (hecke_diamond N Δ p hℓ hgood).symm.eq, ← Nat.cast_comm ℓ D] at h
  rw [((frob_commutes N Δ p σ (.dia u)).symm.mul_pow), pow_two D, ← mul_assoc]
  exact h

#print axioms faithful
#print axioms rep_diamond
#print axioms frob_commutes
#print axioms equivariant
#print axioms exists_eval
#print axioms hecke_diamond
#print axioms quadratic
#print axioms twisted_quadratic

end
end Paper60.OggPort.TateRealization
