import Paper60.CMBridgeWork.ThetaExponents
import Paper60.CMBridgeWork.HeckeCharCount

/-! # The shape of a conductor at a possible level drop

If the prime splits and the primitive conductor involves only one of
the primes above it, restriction to rational integers preserves its
whole local exponent. This follows by evaluating the finite count
for the actual character. A drop in level therefore requires every
prime over the rational prime to divide the conductor.
-/

namespace Paper60.CMBridgeWork.IdealCharacters
open NumberField Ideal CMThetaForms DimensionBridge
open TauCeti HeckeRing.GL2 DirichletCharacter
open scoped NumberField

noncomputable section

variable {N D p : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {g : Newform N 2} {ξ : HeckeChar K σ f}

private theorem split_one_side_count (p s n : ℕ) (hp : p.Prime) (hs : s ≤ n) :
    rLocal p .split s (n, 0) = 1 ∧ rLocal p .split s (0, n) = 1 := by
  have ht := Nat.totient_pos.mpr (pow_pos hp.pos n)
  simp [rLocal, unitIndex, vExp, hs, Nat.div_self ht]

private theorem split_one_side_exact_count (p s n : ℕ) (hp : p.Prime) (hs : s < n) :
    eLocal p .split s (n, 0) = 0 ∧ eLocal p .split s (0, n) = 0 := by
  have h : 0 < n := by omega
  have h' : s ≤ n - 1 := by omega
  simp [eLocal, Finset.sum_range_succ, split_one_side_count p s n hp hs.le,
    split_one_side_count p s (n-1) hp h', h, Nat.succ_le_iff]

private theorem exact_count_ne_zero {M : ℕ} [NeZero M] (S : Shapes K M D)
    {a : PF M → ℕ × ℕ} (ha : a ∈ tuples M D) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hM : M = D * absNorm (globalIdeal S a))
    {ρ : FinPart (globalIdeal S a)} (he : Exact ρ) (i : PF M) :
    eLocal i (splitType D i) ((finiteRestriction ρ).conductor.factorization i) (a i) ≠ 0 := by
  have hd : D ∣ M := by rw [hM]; exact dvd_mul_right _ _
  have h : absNorm (globalIdeal S a) ∣ M := Dvd.intro_left D hM.symm
  let ψ := changeLevel h (finiteRestriction ρ)
  let χ := (epsChar M D).toUnitHom / ψ.toUnitHom
  have hu : ρ.comp (integers h) = (epsChar M D).toUnitHom / χ := by
    rw [← finiteRestriction_changeLevel]
    simp [χ, ψ, div_eq_mul_inv]
  have : Finite (Allowed h D χ) := finite_allowed (tuple_ne_zero S ha) h χ
  have hm : 0 < Nat.card (Allowed h D χ) := Nat.card_pos_iff.mpr ⟨⟨⟨ρ,he,hu⟩⟩,this⟩
  have hne : (Nat.card (Allowed h D χ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [local_product S ha hD hd h χ] at hne
  have ht : target D χ = ψ⁻¹ := by
    apply MulChar.equivToUnitHom.injective
    rw [← MulChar.toUnitHom_eq, ← inverse_target hD hd, ← hu, ← finiteRestriction_changeLevel]
    exact (map_inv (MulChar.mulEquivToUnitHom (R := ZMod M) (R' := ℂ)) ψ).symm
  have hc : condExp M D χ i = (finiteRestriction ρ).conductor.factorization i := by
    change (target D χ).conductor.factorization i = _
    rw [ht,conductor_inv,conductor_changeLevel]
  rw [← hc]
  exact Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _)

/-- Away from the discriminant, loss under restriction at a split prime
requires factors from both primes over it. In particular the conductor
is divisible by the entire principal ideal of the rational prime. -/
theorem split_conductor_of_restriction_loss (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) {ρ : FinPart f} (he : Exact ρ)
    (hp : p.Prime) (hs : splitType D p = .split)
    (hlt : (finiteRestriction ρ).conductor.factorization p < (absNorm f).factorization p) :
    f ≤ span {(p : 𝓞 K)} := by
  have hD0 : D ≠ 0 := fun h => discr_ne_zero K (by simp [hd,h])
  let M := D * absNorm f
  have hM : M = D * absNorm f := rfl
  have : NeZero M := ⟨mul_ne_zero hD0 (absNorm_eq_zero_iff.not.mpr hf)⟩
  have hpm : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right
    ((hp.dvd_iff_one_le_factorization (absNorm_eq_zero_iff.not.mpr hf)).mpr
      (Nat.zero_lt_of_lt hlt)) _,NeZero.ne M⟩
  let S : Shapes K M D := fun i ↦
    Classical.choice (quadratic_shape hK hd (Nat.prime_of_mem_primeFactors i.property))
  obtain ⟨a,ha,ha'⟩ := global_surjective S (dvd_of_eq hM.symm)
  clear_value M
  subst f
  let i : PF M := ⟨p,hpm⟩
  have hne := exact_count_ne_zero S ha (hd ▸ Multiquadratic.isFundamentalDiscr_discr hK) hM he i
  change eLocal p (splitType D p) ((finiteRestriction ρ).conductor.factorization p) (a i) ≠ 0 at hne
  rw [hs] at hne
  conv at hlt => rhs; rw [norm_tuple S ha, factorization_idealNorm, dite_eq_left hpm, hs]
  change _ < (a i).1 + (a i).2 at hlt
  have hx : (a i).1 ≠ 0 := by
    intro hz
    rw [hz, zero_add] at hlt
    exact hne (by simpa only [← hz, Prod.mk.eta] using (split_one_side_exact_count _ _ _ hp hlt).2)
  have hy : (a i).2 ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hlt
    exact hne (by simpa only [← hz, Prod.mk.eta] using (split_one_side_exact_count _ _ _ hp hlt).1)
  have hm : maxIndex 1 (kind D i) ≤ a i := by
    change maxIndex 1 (kind D p) ≤ a i
    rw [kind, hs]
    exact Prod.mk_le_mk.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx, Nat.one_le_iff_ne_zero.mpr hy⟩
  refine (iInf_le (fun j => (S j).J (a j)) i).trans (((S i).anti hm).trans ?_)
  rw [(S i).base,pow_one]


/-- The arithmetic obstruction at any prime where the level could be lowered. -/
theorem MatchesAway.support_of_exponent_lt (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥)
    (hξ : ξ.IsPrimitive) (hp : p.Prime)
    (hlt : N.factorization p < (D * absNorm f).factorization p) :
    p ∣ absNorm f ∧ (splitType D p = .split → f ≤ span {(p : 𝓞 K)}) := by
  rcases hg.of_exponent_lt hK hd hf hlt with ⟨hpd,hpf⟩ | he
  · refine ⟨hpf, fun hs => ?_⟩
    have hz : kroneckerSym (-(D : ℤ)) p = 0 := by
      rw [kroneckerSym_eq_zero_iff,Int.gcd,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_natCast,
        Nat.gcd_comm]
      exact hp.coprime_iff_not_dvd.not.mpr (not_not.mpr hpd)
    simp [splitType,hz] at hs
  · exact ⟨(hp.dvd_iff_one_le_factorization (absNorm_eq_zero_iff.not.mpr hf)).mpr
      (Nat.zero_lt_of_lt he),fun hs => split_conductor_of_restriction_loss hK hd hf
      ((primitive_iff hf ξ).mp hξ) hp hs he⟩

private theorem exists_prime_over_norm (hp : p.Prime) {I : Ideal (𝓞 K)} (hI : p ∣ absNorm I) :
    ∃ R : Ideal (𝓞 K), R.IsMaximal ∧ span {(p : 𝓞 K)} ≤ R ∧ I ≤ R := by
  obtain ⟨R,hR,hr,hRI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hI
  refine ⟨R,hR,(span_singleton_le_iff_mem _).mpr ?_,Ideal.dvd_iff_le.mp hRI⟩
  have hmem : (p : ℤ) ∈ R.under ℤ := by rw [hr]; exact Ideal.subset_span (by simp)
  simpa only [map_natCast] using (Ideal.mem_under ℤ R).mp hmem

private theorem le_factor_of_norm (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (e : span {(p : 𝓞 K)} = P * P)
    {I : Ideal (𝓞 K)} (hI : p ∣ absNorm I) : I ≤ P := by
  obtain ⟨R,hR,hr,hRI⟩ := exists_prime_over_norm hp hI
  rw [e,hR.isPrime.mul_le,or_self_iff] at hr
  rwa [(hP.isMaximal hP0).eq_of_le hR.ne_top hr]

/-- Every ideal with norm divisible by this prime meets the conductor.
On the dual side, one can also remove a prime P from the conductor
so that P times the ideal is contained in the rational ideal (N P). -/
theorem norm_support (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hp : p.Prime) (hs : p ∣ absNorm f ∧ (splitType D p = .split → f ≤ span {(p : 𝓞 K)}))
    {I : Ideal (𝓞 K)} (hI : p ∣ absNorm I) :
    I ⊔ f ≠ ⊤ ∧ ∃ P : Ideal (𝓞 K), P ≠ ⊤ ∧ P ∣ f ∧ P * I ≤ span {(absNorm P : 𝓞 K)} := by
  have bad {P : Ideal (𝓞 K)} (hn : P ≠ ⊤) (hf : f ≤ P) (hi : I ≤ P) : I ⊔ f ≠ ⊤ :=
    fun ht => hn (top_unique (ht ▸ sup_le hi hf))
  cases ht : splitType D p with
  | ram =>
    obtain ⟨P,hP,hn,he⟩ := ramified_prime_ideal hK hd hp ht
    have hP0 := absNorm_eq_zero_iff.not.mp (hn.trans_ne hp.ne_zero)
    rw [pow_two] at he
    have hf := le_factor_of_norm hp hP hP0 he hs.1
    have hi := le_factor_of_norm hp hP hP0 he hI
    refine ⟨bad hP.ne_top hf hi,P,hP.ne_top,Ideal.dvd_iff_le.mpr hf,?_⟩
    rw [hn,he]
    exact Ideal.mul_mono le_rfl hi
  | inert =>
    obtain ⟨hP,hn⟩ := inert_prime_ideal hK hd hp ht
    have hm := hP.isMaximal (absNorm_eq_zero_iff.not.mp (hn.trans_ne (pow_ne_zero _ hp.ne_zero)))
    have le {A : Ideal (𝓞 K)} (ha : p ∣ absNorm A) : A ≤ span {(p : 𝓞 K)} := by
      obtain ⟨R,hR,hr,hRA⟩ := exists_prime_over_norm hp ha
      rwa [hm.eq_of_le hR.ne_top hr]
    refine ⟨bad hP.ne_top (le hs.1) (le hI),_,hP.ne_top,Ideal.dvd_iff_le.mpr (le hs.1),?_⟩
    rw [hn,Nat.cast_pow,← Ideal.span_singleton_pow,pow_two]
    exact Ideal.mul_mono le_rfl (le hI)
  | split =>
    obtain ⟨P,Q,hP,hQ,-,hn,hn',he⟩ := split_prime_ideals hK hd hp ht
    obtain ⟨R,hR,hr,hRI⟩ := exists_prime_over_norm hp hI
    have hf := hs.2 ht
    refine ⟨bad hR.ne_top (hf.trans hr) hRI,?_⟩
    rw [he,hR.isPrime.mul_le] at hr
    rw [he] at hf
    rcases hr with h | h
    · rw [← (hP.isMaximal (absNorm_eq_zero_iff.not.mp (hn.trans_ne hp.ne_zero))).eq_of_le
        hR.ne_top h] at hRI
      refine ⟨Q,hQ.ne_top,Ideal.dvd_iff_le.mpr (hf.trans Ideal.mul_le_right),?_⟩
      rw [hn',he,mul_comm Q]
      exact Ideal.mul_mono hRI le_rfl
    · rw [← (hQ.isMaximal (absNorm_eq_zero_iff.not.mp (hn'.trans_ne hp.ne_zero))).eq_of_le
        hR.ne_top h] at hRI
      refine ⟨P,hP.ne_top,Ideal.dvd_iff_le.mpr (hf.trans Ideal.mul_le_left),?_⟩
      rw [hn,he]
      exact Ideal.mul_mono le_rfl hRI

end
end Paper60.CMBridgeWork.IdealCharacters
