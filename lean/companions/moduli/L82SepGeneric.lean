import CheckDiamondRealization
import Paper60.OpusFour.Separation2
import L82PowerSeparates

/-! # `PowerSeparates` from two Hecke tests at a good odd prime (Worker 2)

The Frobenius-at-`p` argument of `DiamondCompare.realize`, re-done so that the operators stay
explicit: `G = E · Frob_σ`, `H = T_p`, `ε = ⟨d⟩` on `ℚ₂ ⊗ T₂(J_Δ(N))`, where `E = ⟨p⟩` is
either `1` (`p ∈ Δ`) or `⟨d⟩` (`⟨p⟩ = ⟨d⟩`, the twisted case). If on the complex cusp forms
`T_p` is annihilated by `∏ (X − c) · ∏ (X² + aX + b)` on the `⟨d⟩ = 1` part and `T_p = 0` on
the `⟨d⟩ = −1` part (and `p ∤ c`, `p ∤ b`), then `Paper60.OpusFour.Separation.commute_of_plus_factors` gives
`PowerSeparates N Δ d`: every `u` commuting with `Frob_σ^n` (`n > 0`) commutes with `⟨d⟩`, since
`(E Frob_σ)^{2n} = Frob_σ^{2n}`. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open ModularCurve Paper60.OggPort Paper60.OggPort.TateRealization Paper60.OggPort.DiamondCompare
open IndependentWork.HeckeInclusion Paper60.OggHecke AlgebraicCurve Polynomial
open scoped TensorProduct

local notation "Qb" => AlgebraicClosure ℚ

/-- The integer polynomial `∏ (X − c) · ∏ (X² + aX + b)`. -/
noncomputable def plusPoly (cs : List ℤ) (qs : List (ℤ × ℤ)) : Polynomial ℤ :=
  (cs.map fun c : ℤ ↦ X - C c).prod * (qs.map fun ab : ℤ × ℤ ↦ X ^ 2 + C ab.1 * X + C ab.2).prod

theorem aeval_plusPoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : Module.End K V) (cs : List ℤ) (qs : List (ℤ × ℤ)) :
    aeval H (plusPoly cs qs) =
      (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod *
        (qs.map fun ab : ℤ × ℤ ↦ H ^ 2 + (ab.1 : Module.End K V) * H + (ab.2 : Module.End K V)).prod := by
  simp only [plusPoly, map_mul, map_list_prod, List.map_map]
  congr 2
  · refine List.map_congr_left fun c _ ↦ ?_
    simp [Function.comp_apply]
  · refine List.map_congr_left fun ab _ ↦ ?_
    simp [Function.comp_apply]

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "EndV" => Module.End ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ))

/-- **`PowerSeparates` from the two Hecke tests at a good odd prime `p`.** -/
theorem powerSeparates_of_cusp_tests (d : (ZMod N)ˣ)
    {p : ℕ} [NeZero p] (hp : Nat.Prime p) (hgood : ¬ p ∣ N) (hodd : p ≠ 2)
    (twist : Bool) (he : if twist then ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) = d
      else ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) ∈ Δ)
    (cs : List ℤ) (qs : List (ℤ × ℤ))
    (hpc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c ^ 2) (hpq : ∀ ab ∈ qs, ¬ (p : ℤ) ∣ ab.2)
    (hs : diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d ^ 2 = 1)
    (hplus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = f →
      aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) (plusPoly cs qs) f = 0)
    (hminus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = -f →
      heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p f = 0) :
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
  have rel := transfer (eval N Δ) r (fun z hz => hk z (eval_kernel N Δ z hz)) t (x d)
    (plusPoly cs qs) X
  unfold x at rel hx
  rw [cd, ct, ht, hx] at rel
  obtain ⟨hs', hp', hm'⟩ := rel hs hplus (fun f hf ↦ by rw [aeval_X]; exact hminus f hf)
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
  have hplus' : ∀ v, D v = v →
      ((cs.map fun c : ℤ ↦ H - (c : EndV)).prod *
        (qs.map fun ab : ℤ × ℤ ↦ H ^ 2 + (ab.1 : EndV) * H +
          (ab.2 : EndV)).prod) v = 0 := by
    intro v hv
    rw [← aeval_plusPoly]
    exact hp' v hv
  have hzero : ∀ v, D v = -v → H v = 0 := by
    intro v hv
    simpa using hm' v hv
  have hc := Paper60.OpusFour.Separation.commute_of_plus_factors p cs qs hpc hpq (E * F) H D
    (if twist then D else 1) w (hHE.symm.mul_left (frob_commutes N Δ 2 σ _))
    (hED.mul_left (frob_commutes N Δ 2 σ _)) hHD
    (by cases twist <;> simp) hq hs' hzero hplus' (by omega : 0 < 2 * n) hw'
  exact hc.symm

end Paper60.Lemma82

#print axioms Paper60.Lemma82.aeval_plusPoly
#print axioms Paper60.Lemma82.powerSeparates_of_cusp_tests
