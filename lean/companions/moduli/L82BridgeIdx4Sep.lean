import CheckDiamondRealization
import L82PowerSeparates

/-! # `PowerSeparates` from an existing Frobenius separation lemma (Worker 1)

Two generic producers of `Paper60.Lemma82.PowerSeparates N Δ d`, for use with the
separation lemmas already in the main checkout (`Row48Hecke.Normality`,
`Row72Hecke.Normality`, `Row40Hecke.Normality`).

* `powerSeparates_of_frobenius_sep`: the Galois layer. Let `p ≠ 2` be a good prime,
  `E = ⟨p⟩`, `H = T_p`, `F = Frob_σ` on `V₂ = ℚ₂ ⊗ T₂(J_Δ(N))` for a Frobenius `σ` at `p`.
  If `E ^ m = 1` (`m > 0`) and every endomorphism commuting with a positive power of any
  `G` satisfying the twisted quadratic `G² − H G + p E = 0` (and commuting with `H`, `E`)
  commutes with `⟨d⟩`, then `PowerSeparates N Δ d`: indeed `(E F)^{m n} = (F^n)^m`.
* `powerSeparates_of_twisted_involution`: the case `⟨p⟩ = ⟨d⟩` of order two, with the
  Hecke tests on the two `⟨d⟩`-eigenspaces of the complex cusp forms transferred to `V₂`
  by `DiamondCompare.transfer` (as in `DiamondCompare.realize`). The separation argument
  itself is an abstract hypothesis `sep`, discharged per level by the existing
  `commute_delta_of_commute_frobenius_pow`. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open ModularCurve Paper60.OggPort Paper60.OggPort.TateRealization Paper60.OggPort.DiamondCompare
open IndependentWork.HeckeInclusion Paper60.OggHecke AlgebraicCurve Polynomial
open scoped TensorProduct

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "V₂" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ)
local notation "EndV" => Module.End ℚ_[2] V₂

/-- Galois layer: an abstract separation statement for the twisted Frobenius
`G = ⟨p⟩ · Frob` gives `PowerSeparates`. -/
theorem powerSeparates_of_frobenius_sep (d : (ZMod N)ˣ) {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hgood : ¬ p ∣ N) (hodd : p ≠ 2) {m : ℕ} (hm : 0 < m)
    (hEm : op N Δ 2 (CohCarrier.Gen.dia (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))
      ^ m = 1)
    (sep : ∀ G : EndV,
      Commute G (op N Δ 2 (CohCarrier.Gen.T p hp (by simp) hgood)) →
      Commute G (op N Δ 2 (CohCarrier.Gen.dia
        (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))) →
      G ^ 2 - op N Δ 2 (CohCarrier.Gen.T p hp (by simp) hgood) * G +
        (p : EndV) * op N Δ 2 (CohCarrier.Gen.dia
          (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood))) = 0 →
      ∀ w : EndV, ∀ k : ℕ, 0 < k → Commute w (G ^ k) → Commute w (op N Δ 2 (CohCarrier.Gen.dia d))) :
    PowerSeparates N Δ d := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, hp⟩
  refine ⟨σ, fun w n hn hw => ?_⟩
  have hEF := (frob_commutes N Δ 2 σ
    (CohCarrier.Gen.dia (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))).symm
  have hHE := hecke_diamond N Δ 2 hp hgood
  have hq := twisted_quadratic N Δ 2 σ hp hgood hodd A hA hσ
  have hpow : (op N Δ 2 (CohCarrier.Gen.dia (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))
      * frob N Δ 2 σ) ^ (m * n) = (frob N Δ 2 σ ^ n) ^ m := by
    rw [hEF.mul_pow, pow_mul _ m n, hEm, one_pow, one_mul, ← pow_mul, Nat.mul_comm]
  have hw' : Commute w ((op N Δ 2 (CohCarrier.Gen.dia
      (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood))) * frob N Δ 2 σ) ^ (m * n)) := by
    rw [hpow]
    exact (hw.pow_left m).symm
  exact (sep _ (hHE.symm.mul_left (frob_commutes N Δ 2 σ _))
    ((Commute.refl _).mul_left (frob_commutes N Δ 2 σ _)) hq w (m * n) (Nat.mul_pos hm hn) hw').symm

/-- Involution layer: `⟨p⟩ = ⟨d⟩` is an involution on the cusp forms, and `T_p` is
annihilated by `P` on `⟨d⟩ = 1` and by `Q` on `⟨d⟩ = −1`. The separation argument is
the hypothesis `sep` (an existing per-level lemma). -/
theorem powerSeparates_of_twisted_involution (d : (ZMod N)ˣ) {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hgood : ¬ p ∣ N) (hodd : p ≠ 2)
    (he : ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) = d)
    (P Q : Polynomial ℤ)
    (hs : diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d ^ 2 = 1)
    (hplus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = f →
      Polynomial.aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) P f = 0)
    (hminus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = -f →
      Polynomial.aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) Q f = 0)
    (sep : ∀ G H δ w : EndV, Commute G H → Commute G δ → Commute H δ →
      G ^ 2 - H * G + (p : EndV) * δ = 0 → δ ^ 2 = 1 →
      (∀ v, δ v = v → Polynomial.aeval H P v = 0) →
      (∀ v, δ v = -v → Polynomial.aeval H Q v = 0) →
      ∀ k : ℕ, 0 < k → Commute w (G ^ k) → Commute w δ) :
    PowerSeparates N Δ d := by
  subst he
  let u := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)
  let t : MvPolynomial (GoodHeckeGen N ∅) ℤ := MvPolynomial.X (.inl ⟨p, hp, hgood, by simp⟩)
  let x (b : (ZMod N)ˣ) : MvPolynomial (GoodHeckeGen N ∅) ℤ := MvPolynomial.X (.inr b)
  let H := op N Δ 2 (CohCarrier.Gen.T p hp (by simp) hgood)
  let D := op N Δ 2 (CohCarrier.Gen.dia u)
  obtain ⟨r, hr, hdia, hk⟩ := exists_eval N Δ 2 hp hgood
  have ht : r t = H := hr
  have hx : r (x u) = D := hdia u
  have ct : eval N Δ t = heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p :=
    eval_hecke N Δ hp hgood
  have cd := eval_diamond N Δ u
  have rel := transfer (eval N Δ) r (fun z hz => hk z (eval_kernel N Δ z hz)) t (x u) P Q
  unfold x at rel hx
  rw [cd, ct, ht, hx] at rel
  obtain ⟨hs', hp', hm'⟩ := rel hs hplus hminus
  have hHD : Commute H D := ht ▸ hx ▸ (Commute.all t (x u)).map r
  exact powerSeparates_of_frobenius_sep u hp hgood hodd (m := 2) (by norm_num) hs'
    (fun G hGH hGD hq w k hk hw => sep G H D w hGH hGD hHD hq hs' hp' hm' k hk hw)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.powerSeparates_of_frobenius_sep
#print axioms Paper60.Lemma82.powerSeparates_of_twisted_involution
