import Paper60.CMBridgeWork.RibetModulus

/-! # The complete newform count from good Euler factors

For Proposition 6.3, the forward existence assertion only needs to identify
the good Euler factors of a newform at the predicted level. On the converse
side even finitely many more primes may be excluded and the modulus may be
unknown. Strong multiplicity one on both sides supplies the bijection. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2 UpperHalfPlane
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {D : ℕ}

theorem MatchesAway.unique_character {M : ℕ} [NeZero M] {G : Newform M 2}
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    {x y : PrimChar K σ} (hx : x.1 ≠ ⊥) (hy : y.1 ≠ ⊥)
    (hg : MatchesAway G x.2.val) (hh : MatchesAway G y.2.val) : x = y := by
  obtain ⟨S,hS⟩ := hg
  obtain ⟨T,hT⟩ := hh
  apply primitive_eq_of_coefficients_away hK hd x y hx hy (S ∪ T ∪ M.primeFactors)
  intro p hp hpS
  simp only [Finset.mem_union,not_or] at hpS
  have hpM : p.Coprime M := hp.coprime_iff_not_dvd.mpr fun h ↦
    hpS.2 (Nat.mem_primeFactors.mpr ⟨hp,h,NeZero.ne M⟩)
  obtain ⟨a,b⟩ := hS p hp hpM hpS.1.1
  obtain ⟨c,d⟩ := hT p hp hpM hpS.1.2
  exact ⟨a.symm.trans c,b.symm.trans d⟩

/-- Only the good prime and prime-square coefficients are prescribed. -/
def ThetaGoodPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (x : PrimChar K σ) (M : ℕ+), (M : ℕ) = D * absNorm x.1 →
      ∃ g : Newform M 2, ∀ p : ℕ, p.Prime → ¬p ∣ (M : ℕ) →
        (qExpansion 1 g.toCuspForm).coeff p = thetaCoeff x.2.val p ∧
        (qExpansion 1 g.toCuspForm).coeff (p ^ 2) = thetaCoeff x.2.val (p ^ 2)

theorem ThetaModularity.goodPrimes (ht : ThetaModularity) : ThetaGoodPrimes := by
  intro L _ _ τ d hL hd x M hM
  obtain ⟨g,hg⟩ := ht L τ d hL hd x M hM
  exact ⟨g,fun p hp _ ↦ ⟨hg ⟨p,hp.pos⟩,hg ⟨p^2,pow_pos hp.pos _⟩⟩⟩

theorem ThetaGoodPrimes.exists_match (ht : ThetaGoodPrimes)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (x : PrimChar K σ) (M : ℕ+) (hM : (M : ℕ) = D * absNorm x.1) :
    ∃ g : Newform M 2, MatchesAway g x.2.val ∧ HasCMBy g D := by
  obtain ⟨g,hg⟩ := ht K σ D hK hd x M hM
  refine ⟨g, ⟨∅,fun p hp h _ ↦ hg p hp (hp.coprime_iff_not_dvd.mp h)⟩, ?_⟩
  intro p hp hpM hk
  rw [(hg p hp hpM).1]
  exact thetaCoeff_prime_eq_zero hK x.2.val hp (by rw [hd]; exact hk)

theorem ribetAtLevel_of_goodPrimes (ht : ThetaGoodPrimes) (hr : RibetUnramified) :
    RibetAwayAtLevel := by
  intro L _ _ τ d hL hd M g hg
  obtain ⟨x,hx,he⟩ := hr.away L τ d hL hd M g hg
  have hD : Int.IsFundamentalDiscr (-(d : ℤ)) := hd ▸ Multiquadratic.isFundamentalDiscr_discr hL
  have hd0 : d ≠ 0 := fun h ↦ hD.ne_zero (by simp [h])
  let J : ℕ+ := ⟨d * absNorm x.1,Nat.pos_of_ne_zero
    (mul_ne_zero hd0 (absNorm_eq_zero_iff.not.mpr hx))⟩
  obtain ⟨f,hf,_⟩ := ht.exists_match hL hd x J rfl
  exact ⟨x,(he.level_and_form hf).1,he⟩

theorem ribetHeckeCount_of_goodPrimes (ht : ThetaGoodPrimes) (hr : RibetUnramified) :
    DimensionBridge.RibetHeckeCount := by
  intro N _ χ hχ D hD M hM
  have hR := ribetAtLevel_of_goodPrimes ht hr
  obtain ⟨L,_,_,τ,hL,hd⟩ := quadratic_field hD
  let A := {g : Newform M 2 // DimensionBridge.Induces g hM χ ∧ DimensionBridge.HasCMBy g D}
  let B := {x : PrimChar L τ // (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.val D N χ}
  have ex (x : B) : ∃ g : A, MatchesAway g.val x.val.2.val := by
    obtain ⟨g,hg,hcm⟩ := ht.exists_match hL hd x.val M x.property.1
    have e := theta_nebentypus_away hL hd x.val M g (dvd_of_eq x.property.1.symm) hg
    exact ⟨⟨g,(induces_iff_thetaInduces hM g _ D e χ).mpr x.property.2,hcm⟩,hg⟩
  choose q hq using ex
  have hn (x : B) : x.val.1 ≠ ⊥ := by
    intro e
    exact M.property.ne' (by change (M : ℕ) = 0; rw [x.property.1,e,absNorm_bot,mul_zero])
  have hi : Function.Injective q := by
    intro x y he
    have h := hq x
    rw [he] at h
    exact Subtype.ext (MatchesAway.unique_character hL hd (hn x) (hn y) h (hq y))
  have hs : Function.Surjective q := by
    intro g
    obtain ⟨x,hx,hg⟩ := hR L τ D hL hd M g.val g.property.2
    have e := theta_nebentypus_away hL hd x M g.val (dvd_of_eq hx.symm) hg
    let y : B := ⟨x,hx,(induces_iff_thetaInduces hM g.val _ D e χ).mp g.property.1⟩
    exact ⟨y,Subtype.ext ((hq y).eq hg)⟩
  have hc : Nat.card A = Nat.card B :=
    (Nat.card_congr (Equiv.ofBijective q ⟨hi,hs⟩)).symm
  rw [hc]
  exact heckeCharCount τ hL hd hD N χ hχ M hM

end Paper60.CMBridgeWork.IdealCharacters
