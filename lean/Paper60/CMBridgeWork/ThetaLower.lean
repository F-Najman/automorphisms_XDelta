import Paper60.CMBridgeWork.ThetaTransformation
import Paper60.CMBridgeWork.RibetBound

/-! # A lower bound on each CM contribution

For every primitive Hecke character of predicted level `J` the theta
eigenform gives an associated CM newform at some level `M ∣ J`. Each
shift `d` with `d J ∣ N` is therefore available at the actual level.
The prime and prime-square coefficients recover the nebentypus at `N`.
They also recover the primitive character, so none of these indices
coincide. A strict drop of level would make a further shift available.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms DimensionBridge
open TauCeti HeckeRing.GL2 UpperHalfPlane
open scoped NumberField

noncomputable section

variable {N M D : ℕ} [NeZero N] [NeZero M] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- Recover the common character at level `N` without identifying the
newform level with the predicted theta level. -/
theorem MatchesAway.induces {f : Ideal (𝓞 K)} {ξ : HeckeChar K σ f} {g : Newform M 2}
    (hg : MatchesAway g ξ) (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hDN : D ∣ N) (hMN : M ∣ N) (hχ : ThetaInduces ξ D N χ) :
    DimensionBridge.Induces g hMN χ := by
  obtain ⟨S,hS⟩ := hg
  refine MonoidHom.ext fun u ↦ Units.ext ?_
  obtain ⟨p,⟨hp,hpu⟩,hpS⟩ :=
    (Nat.infinite_setOfPred_prime_and_eq_mod u.isUnit).exists_notMem_finset S
  have hpN := (ZMod.isUnit_iff_coprime p N).mp (hpu ▸ u.isUnit)
  have hpM := hpN.coprime_dvd_right hMN
  have hpD := hp.coprime_iff_not_dvd.mp (hpN.coprime_dvd_right hDN)
  have hu : ZMod.unitOfCoprime p hpN = u := Units.ext (by simpa using hpu)
  obtain ⟨h₁,h₂⟩ := hS p hp hpM hpS
  have hz := hχ u p (by simpa using hpu)
  rw [Int.cast_natCast, Int.cast_natCast] at hz
  rw [MonoidHom.comp_apply, ← hu, ZMod.unitsMap_unitOfCoprime, char_prime_eq_coeff g hp hpM,
    h₁, h₂, ← pow_two, thetaCoeff_prime_sq_sub_thetaCoeff_sq hK hd ξ hp hpD,
    show (2 : ℤ) - 1 = 1 from rfl, zpow_one, div_eq_iff (Nat.cast_ne_zero.mpr hp.ne_zero), hu]
  exact hz.symm

omit [NeZero N] in
private theorem thetaIndex_ne_bot (x : ThetaIndex σ D χ) : x.2.val.1 ≠ ⊥ := by
  intro e
  have h := x.2.property.1
  rw [e, absNorm_bot, mul_zero] at h
  exact x.1.val.1.property.ne' h

/-- Inject the predicted index set into the actual CM oldform index set,
preserving the shift and the good Euler factors. -/
theorem exists_thetaIndex_embedding (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (χ : (ZMod N)ˣ →* ℂˣ) :
    ∃ q : ThetaIndex σ D χ ↪ cmIndexBy N χ D, ∀ x,
      (q x).val.1.val.2 = x.1.val.2 ∧ MatchesAway (q x).val.2 x.2.val.2.val := by
  have ex (x : ThetaIndex σ D χ) : ∃ a : cmIndexBy N χ D,
      a.val.1.val.2 = x.1.val.2 ∧ MatchesAway a.val.2 x.2.val.2.val := by
    obtain ⟨⟨⟨J,d⟩,hp⟩,x,hx,hχ⟩ := x
    change (d : ℕ) * J ∣ N at hp
    change (J : ℕ) = D * absNorm x.1 at hx
    obtain ⟨M,hM0,g,hM,hcm,hg,-⟩ := exists_theta_newform_at_divisor hK hd x.2.val hx
    have hm : (d : ℕ) * M ∣ N := dvd_trans (Nat.mul_dvd_mul_left d hM) hp
    have hDN : D ∣ N := dvd_trans (by rw [hx]; exact dvd_mul_right _ _)
      (dvd_of_mul_left_dvd hp)
    let L : ℕ+ := ⟨M,NeZero.pos _⟩
    exact ⟨⟨⟨⟨(L,d),hm⟩,g⟩,hg.induces hK hd hDN (dvd_of_mul_left_dvd hm) hχ,hcm⟩,rfl,hg⟩
  choose q hq using ex
  refine ⟨⟨q,?_⟩,hq⟩
  intro a b hab
  obtain ⟨ha,hg⟩ := hq a
  obtain ⟨hb,hh⟩ := hq b
  rw [hab] at ha hg
  have he := MatchesAway.unique_character hK hd (thetaIndex_ne_bot a) (thetaIndex_ne_bot b) hg hh
  have eJ : a.1.val.1 = b.1.val.1 := by
    apply PNat.eq
    rw [a.2.property.1, he]
    exact b.2.property.1.symm
  have ep : a.1 = b.1 := Subtype.ext (Prod.ext eJ (ha.symm.trans hb))
  exact Sigma.ext ep (by
    obtain ⟨p,x⟩ := a
    obtain ⟨p',y⟩ := b
    change p = p' at ep
    subst p'
    exact heq_of_eq (Subtype.ext he))

/-- Lower bound by the exact arithmetic character count, valid also for
the two fields with extra units. -/
theorem thetaIndex_le_index (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (χ : (ZMod N)ˣ →* ℂˣ) :
    Nat.card (ThetaIndex σ D χ) ≤ Nat.card (cmIndexBy N χ D) := by
  obtain ⟨q,-⟩ := exists_thetaIndex_embedding σ hK hd χ
  exact Nat.card_le_card_of_injective q q.injective

/-- **Proposition 6.3, lower bound per field** for `D > 4`. No converse
classification or conductor estimate for CM newforms is required. -/
theorem finrank_cmSubspaceBy_ge (hχ : DimensionBridge.IsEvenChar χ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hDN : D ∣ N) (h4 : 4 < D) :
    classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p ≤
      (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) := by
  obtain ⟨L,_,_,τ,hL,hd⟩ := quadratic_field hD
  rw [cmSubspaceBy,finrank_span_lrForm_image, ← (thetaIndex_count τ hL hd hDN hχ).2 h4]
  exact Int.ofNat_le.mpr (thetaIndex_le_index τ hL hd χ)

/-- If the reverse numerical inequality holds, the largest shift `N/M`
of every CM newform at `M ∣ N` is hit. This recovers the predicted
divisibility for the character matching that newform. -/
theorem exists_match_of_index_le (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ))
    (hcard : Nat.card (cmIndexBy N χ D) ≤ Nat.card (ThetaIndex σ D χ))
    {g : Newform M 2} (hM : M ∣ N) (hi : DimensionBridge.Induces g hM χ)
    (hcm : DimensionBridge.HasCMBy g D) :
    ∃ x : PrimChar K σ, D * absNorm x.1 ∣ M ∧ MatchesAway g x.2.val := by
  have := finite_theta_fibers σ hK hd χ
  let := Fintype.ofFinite (ThetaIndex σ D χ)
  let := Fintype.ofFinite (cmIndexBy N χ D)
  obtain ⟨q,hq⟩ := exists_thetaIndex_embedding σ hK hd χ
  have hs : Function.Surjective q := by
    refine ((Fintype.bijective_iff_injective_and_card q).mpr ⟨q.injective, ?_⟩).2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.le_antisymm (thetaIndex_le_index σ hK hd χ) hcard
  let d : ℕ+ := ⟨N / M, Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hM) (NeZero.pos _)⟩
  let J : ℕ+ := ⟨M,NeZero.pos _⟩
  have he : (d : ℕ) * J = N := Nat.div_mul_cancel hM
  let a : cmIndexBy N χ D := ⟨⟨⟨(J,d),dvd_of_eq he⟩,g⟩,hi,hcm⟩
  obtain ⟨x,hx⟩ := hs a
  obtain ⟨heq,hg⟩ := hq x
  rw [hx] at heq hg
  change d = x.1.val.2 at heq
  refine ⟨x.2.val, Nat.dvd_of_mul_dvd_mul_left d.property ?_,hg⟩
  have h := x.1.property
  change (x.1.val.2 : ℕ) * x.1.val.1 ∣ N at h
  have hm : (d : ℕ) * M = N := he
  rw [← heq,x.2.property.1] at h
  exact dvd_trans h (dvd_of_eq hm.symm)

/-- At fixed ambient level, character and discriminant, the matching
upper bound forces the full theta expansion at every contributing newform. -/
theorem isThetaOf_of_index_le (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ))
    (hcard : Nat.card (cmIndexBy N χ D) ≤ Nat.card (ThetaIndex σ D χ))
    {g : Newform M 2} (hM : M ∣ N) (hi : DimensionBridge.Induces g hM χ)
    (hcm : DimensionBridge.HasCMBy g D) :
    ∃ x : PrimChar K σ, M = D * absNorm x.1 ∧ IsThetaOf g x.2.val := by
  obtain ⟨x,hdiv,hg⟩ := exists_match_of_index_le σ hK hd hcard hM hi hcm
  have : NeZero (D * absNorm x.1) :=
    ⟨(Nat.pos_of_dvd_of_pos hdiv (NeZero.pos _)).ne'⟩
  obtain ⟨L,hL0,G,hL,-,hG,-,hfull⟩ :=
    exists_theta_newform_at_divisor hK hd x.2.val (M := D * absNorm x.1) rfl
  have e := (hG.level_and_form hg).1
  subst L
  have hJ := Nat.dvd_antisymm hL hdiv
  exact ⟨x,hJ,(hG.eq hg) ▸ hfull hJ⟩

/-- At a single level and character a numerical upper bound suffices for
exact newness of every theta series with that induced character. -/
theorem theta_newform_of_index_le (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ))
    (hcard : Nat.card (cmIndexBy N χ D) ≤ Nat.card (ThetaIndex σ D χ))
    (x : PrimChar K σ) (hM : M = D * absNorm x.1) (hMN : M ∣ N)
    (hχ : ThetaInduces x.2.val D N χ) :
    ∃ g : Newform M 2, IsThetaOf g x.2.val := by
  obtain ⟨L,hL0,g,hL,hcm,hg,-,hfull⟩ := exists_theta_newform_at_divisor hK hd x.2.val hM
  have hDN : D ∣ N := dvd_trans (by rw [hM]; exact dvd_mul_right _ _) hMN
  have hi := hg.induces hK hd hDN (dvd_trans hL hMN) hχ
  obtain ⟨y,hdiv,hy⟩ := exists_match_of_index_le σ hK hd hcard _ hi hcm
  have hx0 : x.1 ≠ ⊥ := fun h ↦ NeZero.ne M (by rw [hM,h,absNorm_bot,mul_zero])
  have hy0 : y.1 ≠ ⊥ := by
    intro h
    rw [h,absNorm_bot,mul_zero,zero_dvd_iff] at hdiv
    exact NeZero.ne L hdiv
  have e := MatchesAway.unique_character hK hd hx0 hy0 hg hy
  have hLM := Nat.dvd_antisymm hL (show M ∣ L by rw [hM,e]; exact hdiv)
  subst L
  exact ⟨g,hfull rfl⟩

/-- For `D > 4`, exact newness follows from a bound on the actual
dimension by the explicit product in Proposition 6.3. -/
theorem theta_newform_of_finrank_le (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (h4 : 4 < D) (hχ : DimensionBridge.IsEvenChar χ)
    (hub : (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) ≤
      classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p)
    (x : PrimChar K σ) (hM : M = D * absNorm x.1) (hMN : M ∣ N)
    (hx : ThetaInduces x.2.val D N χ) :
    ∃ g : Newform M 2, IsThetaOf g x.2.val := by
  have hDN : D ∣ N := dvd_trans (by rw [hM]; exact dvd_mul_right _ _) hMN
  rw [cmSubspaceBy,finrank_span_lrForm_image, ← (thetaIndex_count σ hK hd hDN hχ).2 h4] at hub
  exact theta_newform_of_index_le hK hd (Int.ofNat_le.mp hub) x hM hMN hx

/-- The arithmetic converse is equivalent to an upper bound on the number
of CM indices at every level, including levels not divisible by `D`.
This formulation counts primitive characters directly, also for `D = 3, 4`. -/
theorem ribetModulus_iff_index_le :
    RibetModulus ↔ ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
      Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
      ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ),
        Nat.card (cmIndexBy N χ D) ≤ Nat.card (ThetaIndex σ D χ) := by
  constructor
  · intro hr K _ _ σ D hK hd N _ χ
    exact index_le_thetaIndex hr.divisibility σ hK hd χ
  · intro h K _ _ σ D hK hd M g hcm
    have hi : DimensionBridge.Induces g dvd_rfl g.χ := by
      simp only [DimensionBridge.Induces, ZMod.unitsMap_self, MonoidHom.comp_id]
    obtain ⟨x,hx,hg⟩ := exists_match_of_index_le σ hK hd (h K σ D hK hd M g.χ)
      dvd_rfl hi hcm
    exact ⟨x.1,x.2.val,hx,hg⟩

end
end Paper60.CMBridgeWork.IdealCharacters
