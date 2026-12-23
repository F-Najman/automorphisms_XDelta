import CheckDiamondRealization
import L82PowerSeparates

/-! # `PowerSeparates` from two Hecke tests and a linear-algebra separation (Worker 2)

The Frobenius argument of `DiamondCompare.realize` with the operators kept explicit, for
arbitrary integer annihilators `P` (on `⟨d⟩ = 1`) and `Q` (on `⟨d⟩ = −1`) of `T_p` on the complex
cusp forms. The remaining input `hsep` is pure linear algebra on `V₂ = ℚ₂ ⊗ T₂(J_Δ(N))`: commuting
`G, H, ε` with `G² − HG + pE = 0` (`E = 1`, or `E = ε` in the twisted case), `ε² = 1`, `P(H) = 0`
on `ε = 1`, `Q(H) = 0` on `ε = −1`; every `u` commuting with a positive power of `G` commutes with
`ε`. (Lemmas such as `Separation.commute_of_plus_factors`, `commute_row18_of_commute_frobenius_pow`
are of this shape.) Here `G = E · Frob_σ`, and `(E Frob_σ)^{2n} = Frob_σ^{2n}`. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open ModularCurve Paper60.OggPort Paper60.OggPort.TateRealization Paper60.OggPort.DiamondCompare
open IndependentWork.HeckeInclusion Paper60.OggHecke AlgebraicCurve Polynomial
open scoped TensorProduct

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "EndV" => Module.End ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ))

/-- **`PowerSeparates` from Hecke tests at a good odd prime and a separation lemma.** -/
theorem powerSeparates_of_realization (d : (ZMod N)ˣ)
    {p : ℕ} [NeZero p] (hp : Nat.Prime p) (hgood : ¬ p ∣ N) (hodd : p ≠ 2)
    (twist : Bool) (he : if twist then ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) = d
      else ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) ∈ Δ)
    (P Q : Polynomial ℤ)
    (hs : diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d ^ 2 = 1)
    (hplus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = f →
      aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) P f = 0)
    (hminus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = -f →
      aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) Q f = 0)
    (hsep : ∀ (G H ε u : EndV) (k : ℕ), Commute G H → Commute G ε → Commute H ε →
      G ^ 2 - H * G + (p : EndV) * (if twist then ε else 1) = 0 → ε ^ 2 = 1 →
      (∀ x, ε x = x → aeval H P x = 0) → (∀ x, ε x = -x → aeval H Q x = 0) →
      0 < k → Commute u (G ^ k) → Commute u ε) :
    PowerSeparates N Δ d := by
  have : Fact p.Prime := ⟨hp⟩
  let u := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)
  let t : MvPolynomial (GoodHeckeGen N ∅) ℤ := MvPolynomial.X (.inl ⟨p, hp, hgood, by simp⟩)
  let x (b : (ZMod N)ˣ) : MvPolynomial (GoodHeckeGen N ∅) ℤ := MvPolynomial.X (.inr b)
  let H := op N Δ 2 (CohCarrier.Gen.T p hp (by simp) hgood)
  let D := op N Δ 2 (CohCarrier.Gen.dia d)
  let E := op N Δ 2 (CohCarrier.Gen.dia u)
  obtain ⟨r, hr, hdia, hk⟩ := exists_eval N Δ 2 hp hgood
  have ht : r t = H := hr
  have hx : r (x d) = D := hdia d
  have hu : r (x u) = E := hdia u
  have ct : eval N Δ t = heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p :=
    eval_hecke N Δ hp hgood
  have cd := eval_diamond N Δ d
  have rel := transfer (eval N Δ) r (fun z hz => hk z (eval_kernel N Δ z hz)) t (x d) P Q
  unfold x at rel hx
  rw [cd, ct, ht, hx] at rel
  obtain ⟨hs', hp', hm'⟩ := rel hs hplus hminus
  have hHD : Commute H D := ht ▸ hx ▸ (Commute.all t (x d)).map r
  have hED : Commute E D := hu ▸ hx ▸ (Commute.all (x u) (x d)).map r
  have hHE : Commute H E := hecke_diamond N Δ 2 hp hgood
  have hE : E = if twist then D else 1 := by
    cases twist
    · change u ∈ Δ at he
      have hcu := (eval_diamond N Δ u).trans (diamond_trivial N Δ u he)
      have hr' := hk (x u - 1) (eval_kernel N Δ _ (by rw [map_sub, map_one]; exact sub_eq_zero.mpr hcu))
      rw [map_sub, map_one, hu, sub_eq_zero] at hr'
      exact hr'
    · change u = d at he
      rw [← hu, he]
      exact hdia d
  have hE2 : E ^ 2 = 1 := by
    rw [hE]; cases twist
    · simp
    · simpa using hs'
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, hp⟩
  refine ⟨σ, fun w n hn hw ↦ ?_⟩
  let F := frob N Δ 2 σ
  have hEF : Commute E F := (frob_commutes N Δ 2 σ _).symm
  have hq : (E * F) ^ 2 - H * (E * F) + (p : EndV) * (if twist then D else 1) = 0 := by
    rw [← hE]
    exact twisted_quadratic N Δ 2 σ hp hgood hodd A hA hσ
  have hpow : (E * F) ^ (2 * n) = F ^ (2 * n) := by
    rw [hEF.mul_pow, pow_mul E, hE2, one_pow, one_mul]
  have hw' : Commute w ((E * F) ^ (2 * n)) := by
    rw [hpow, pow_mul']
    exact (hw.pow_left 2).symm
  exact (hsep (E * F) H D w (2 * n) (hHE.symm.mul_left (frob_commutes N Δ 2 σ _))
    (hED.mul_left (frob_commutes N Δ 2 σ _)) hHD hq hs' hp' hm' (by omega) hw').symm

end Paper60.Lemma82

#print axioms Paper60.Lemma82.powerSeparates_of_realization
