import CheckDiamondHeckeCompare
import CheckFourierTateRealization
import CheckFourierForget
import Paper60.Yang37Descent

/-! A common Tate realization for the Frobenius arguments in Table 1.
Annihilation by integral polynomials on the two cusp eigenspaces passes
to the corresponding eigenspaces on the rational 2-adic Tate module. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Paper60.OggPort.DiamondCompare

open ModularCurve AlgebraicCurve TateRealization IndependentWork.HeckeInclusion OggHecke
open CongruenceSubgroup Matrix.SpecialLinearGroup ClaudeWork.DescentModular
open scoped MatrixGroups TensorProduct
noncomputable section

private theorem map_eval {A B : Type*} [Ring A] [Ring B] (r : A →+* B)
    (x : A) (P : Polynomial ℤ) :
    r (Polynomial.aeval x P) = Polynomial.aeval (r x) P :=
  (Polynomial.aeval_algHom_apply r.toIntAlgHom x P).symm

/-- Multiply by the unnormalized projectors before transferring, so no
division by two is required in the integral Hecke algebra. -/
theorem transfer {A S V : Type*} [Ring A] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup V] [Module ℚ_[2] V]
    (c : A →+* Module.End ℂ S) (r : A →+* Module.End ℚ_[2] V)
    (hk : ∀ a, c a = 0 → r a = 0) (t d : A) (P Q : Polynomial ℤ)
    (hs : c d ^ 2 = 1)
    (hp : ∀ f, c d f = f → Polynomial.aeval (c t) P f = 0)
    (hm : ∀ f, c d f = -f → Polynomial.aeval (c t) Q f = 0) :
    r d ^ 2 = 1 ∧
    (∀ v, r d v = v → Polynomial.aeval (r t) P v = 0) ∧
    (∀ v, r d v = -v → Polynomial.aeval (r t) Q v = 0) := by
  have hdd (f : S) : c d (c d f) = f := by
    simpa only [pow_two, mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hs f
  have cancel (v : V) (h : v + v = 0) : v = 0 := by
    have he : (2 : ℚ_[2]) • v = 0 := by rwa [two_smul]
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := hk (d ^ 2 - 1) (by rw [map_sub, map_pow, map_one, hs, sub_self])
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at h
  · have h : c (Polynomial.aeval t P * (1 + d)) = 0 := by
      rw [map_mul, map_eval, map_add, map_one]
      apply LinearMap.ext
      intro f
      change Polynomial.aeval (c t) P (f + c d f) = 0
      apply hp
      rw [map_add, hdd, add_comm]
    have h' := hk _ h
    rw [map_mul, map_eval, map_add, map_one] at h'
    intro v hv
    apply cancel
    simpa only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hv,
      map_add, LinearMap.zero_apply] using DFunLike.congr_fun h' v
  · have h : c (Polynomial.aeval t Q * (1 - d)) = 0 := by
      rw [map_mul, map_eval, map_sub, map_one]
      apply LinearMap.ext
      intro f
      change Polynomial.aeval (c t) Q (f - c d f) = 0
      apply hm
      rw [map_sub, hdd, neg_sub]
    have h' := hk _ h
    rw [map_mul, map_eval, map_sub, map_one] at h'
    intro v hv
    apply cancel
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hv,
      sub_neg_eq_add, map_add, LinearMap.zero_apply] using DFunLike.congr_fun h' v

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
local notation "Qb" => AlgebraicClosure ℚ
local notation "U" => Analytic.Aut (gammaDelta N Δ)
local notation "V₂" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ)

theorem deck (ι : Qb →ₐ[ℚ] ℂ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hneg : -1 ∈ Δ) (h : Δ ≤ Δ') (d : (ZMod N)ˣ) (hd : d ∈ Δ') (hd' : d ∉ Δ) :
    let a := fourierAutEquiv N Δ ι hg (diamondAutHBar N Δ d)
    (∀ x, forget h (a x) = forget h x) ∧ a ≠ 1 := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d
  have he : gamma0UnitMap N b = d := hb
  have hb' : (b : SL(2, ℤ)) ∈ gammaDelta N Δ' :=
    Subgroup.mem_map_of_mem _ (show (Gamma0Map N).toHomUnits b ∈ Δ' from hb.symm ▸ hd)
  have heq : fourierAutEquiv N Δ ι hg (diamondAutHBar N Δ d) = analyticDiamond N Δ b := by
    rw [← he, fourierAutEquiv_diamond]
  dsimp only
  rw [heq]
  refine ⟨Yang37.Descent.deck_over h
    ⟨sl2zToPSL2R b, Subgroup.mem_map_of_mem _ hb'⟩, ?_⟩
  intro ha
  have h1 : Analytic.normalizerAut (H := gammaDelta N Δ) 1 = 1 :=
    Subgroup.CompactifiedQuotient.conjBiholomorph_one _
  have hq := (Analytic.normalizerAut_eq_iff (gammaDelta N Δ)).mp (ha.trans h1.symm)
  have hm0 := (QuotientGroup.eq_one_iff _).mp hq
  have hm : sl2zToPSL2R b ∈ Analytic.projectiveGroup (gammaDelta N Δ) := hm0
  obtain ⟨g, hg', he'⟩ := hm
  have hk : g⁻¹ * (b : SL(2, ℤ)) ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he', inv_mul_cancel]
  rw [sl2zToPSL2R_ker] at hk
  have hc : Subgroup.center SL(2, ℤ) ≤ gammaDelta N Δ := center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff N Δ).mpr hneg)
  have hm' : (b : SL(2, ℤ)) ∈ gammaDelta N Δ := by simpa using mul_mem hg' (hc hk)
  obtain ⟨_, u, hu, heq'⟩ := mem_gammaDelta_iff.mp hm'
  have hu' : u = d := (Units.ext heq').trans he
  exact hd' (hu' ▸ hu)

/-- The arithmetic realization for a nontrivial deck diamond. The good-prime
diamond can be either trivial or the deck involution. In the latter case the
twisted quadratic has constant term p times the involution. -/
theorem realize (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hneg : -1 ∈ Δ) (h : Δ ≤ Δ') (d : (ZMod N)ˣ) (hd : d ∈ Δ') (hd' : d ∉ Δ)
    {p : ℕ} [NeZero p] (hp : Nat.Prime p) (hgood : ¬ p ∣ N) (hodd : p ≠ 2)
    (twist : Bool) (he : if twist then ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) = d
      else ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood) ∈ Δ)
    (P Q : Polynomial ℤ)
    (hs : diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d ^ 2 = 1)
    (hplus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = f →
      Polynomial.aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) P f = 0)
    (hminus : ∀ f, diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) d f = -f →
      Polynomial.aeval (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) p) Q f = 0) :
    ∃ (G H D : Module.End ℚ_[2] V₂) (ρ : U →* Module.End ℚ_[2] V₂) (τ : U ≃* U) (a : U),
      Function.Injective ρ ∧ (∀ g, G * ρ g = ρ (τ g) * G) ∧
      Commute G H ∧ Commute G D ∧ Commute H D ∧
      G ^ 2 - H * G + (p : Module.End ℚ_[2] V₂) * (if twist then D else 1) = 0 ∧
      D ^ 2 = 1 ∧
      (∀ v, D v = v → Polynomial.aeval H P v = 0) ∧
      (∀ v, D v = -v → Polynomial.aeval H Q v = 0) ∧
      (∀ x, forget h (a x) = forget h x) ∧ a ≠ 1 ∧ ρ a = D := by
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
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, hp⟩
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have ha := deck ι hg hneg h d hd hd'
  refine ⟨E * frob N Δ 2 σ, H, D, rep N Δ 2 ι hg, twistedAction N Δ ι hg σ u,
    fourierAutEquiv N Δ ι hg (diamondAutHBar N Δ d), faithful N Δ 2 ι hg,
    equivariant N Δ 2 ι hg σ u, hHE.symm.mul_left (frob_commutes N Δ 2 σ _),
    hED.mul_left (frob_commutes N Δ 2 σ _), hHD, ?_, hs', hp', hm',
    ha.1, ha.2, rep_diamond N Δ 2 ι hg d⟩
  rw [← hE]
  exact twisted_quadratic N Δ 2 σ hp hgood hodd A hA hσ

#print axioms realize

#print axioms transfer
#print axioms deck

end
end Paper60.OggPort.DiamondCompare
