import Paper60.CMBridgeWork.RibetReduction

/-! # The CM upper bound only needs divisibility of the conductor

For each oldform V_d g at level N, a match at almost all primes places its
primitive character at a level J dividing the newform level M. The pair
(character, d) then belongs to the count at N, since d J divides N. Strong
multiplicity one recovers M and g from this pair even if J is smaller. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms DimensionBridge
open TauCeti HeckeRing.GL2
open scoped NumberField
noncomputable section

variable {N D : ℕ} {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}

/-- One-sided Ribet input with only a divisibility bound. -/
def RibetDivisibility : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (M : ℕ+) (g : Newform M 2), CMThetaForms.HasCMBy g D →
      ∃ x : PrimChar K σ, D * absNorm x.1 ∣ (M : ℕ) ∧ MatchesAway g x.2.val

theorem RibetAwayAtLevel.divisibility (hr : RibetAwayAtLevel) : RibetDivisibility := by
  intro L _ _ τ d hL hd M g hg
  obtain ⟨x,hx,he⟩ := hr L τ d hL hd M g hg
  exact ⟨x,dvd_of_eq hx.symm,he⟩

abbrev ThetaIndex (σ : K →+* ℂ) (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :=
  Σ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N},
    {x : PrimChar K σ // (p.val.1 : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.val D N χ}

theorem finite_theta_fibers [NeZero N] (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (χ : (ZMod N)ˣ →* ℂˣ)
    (p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}) : Finite
    {x : PrimChar K σ // (p.val.1 : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.val D N χ} := by
  let S : Shapes K N D := fun p ↦
    Classical.choice (quadratic_shape hK hd (Nat.prime_of_mem_primeFactors p.property))
  exact finite_level S σ χ (dvd_of_mul_left_dvd p.property)

/-- Count the full set of characters with oldform shifts, independently of modularity. -/
theorem thetaIndex_count [NeZero N] (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hDN : D ∣ N) {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : DimensionBridge.IsEvenChar χ) :
    (Nat.card (ThetaIndex σ D χ) : ℤ) ≤ classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p ∧
    (4 < D → (Nat.card (ThetaIndex σ D χ) : ℤ) =
      classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p) := by
  have := finite_theta_fibers σ hK hd χ
  let c (J : ℕ+) := Nat.card {x : PrimChar K σ //
    (J : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.val D N χ}
  have hD : Int.IsFundamentalDiscr (-(D : ℤ)) := hd ▸ Multiquadratic.isFundamentalDiscr_discr hK
  have he : Nat.card (ThetaIndex σ D χ) =
      ∑ J : {J : ℕ+ // (J : ℕ) ∣ N}, (N / J.val).divisors.card * c J.val := by
    rw [ThetaIndex, Nat.card_sigma]
    simpa only [smul_eq_mul] using sum_pnatMulDvd_eq_sum_card_divisors_smul (N := N) c
  rw [he,Nat.cast_sum, ← sum_card_divisors_mul_idealSum hDN χ, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun J _ ↦ ?_
    rw [Nat.cast_mul, mul_left_comm (classNum D : ℤ)]
    exact mul_le_mul_of_nonneg_left ((heckeCharCount σ hK hd hD) N χ hχ J.val J.2).1
      (by positivity)
  · intro h4
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Nat.cast_mul, mul_left_comm (classNum D : ℤ)]
    exact congrArg (((N / J.val).divisors.card : ℤ) * ·)
      (((heckeCharCount σ hK hd hD) N χ hχ J.val J.2).2 h4)

theorem index_le_thetaIndex (hr : RibetDivisibility) [NeZero N] (σ : K →+* ℂ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (χ : (ZMod N)ˣ →* ℂˣ) :
    Nat.card (cmIndexBy N χ D) ≤ Nat.card (ThetaIndex σ D χ) := by
  have := finite_theta_fibers σ hK hd χ
  have ex (a : cmIndexBy N χ D) : ∃ t : ThetaIndex σ D χ,
      a.val.1.val.2 = t.1.val.2 ∧ MatchesAway a.val.2 t.2.val.2.val := by
    obtain ⟨⟨⟨⟨M,d⟩,hp⟩,g⟩,hi,hcm⟩ := a
    change (d : ℕ) * M ∣ N at hp
    obtain ⟨x,hx,he⟩ := hr K σ D hK hd M g hcm
    let J : ℕ+ := ⟨D * absNorm x.1, Nat.pos_of_dvd_of_pos hx M.property⟩
    have hj : (d : ℕ) * J ∣ N := dvd_trans (Nat.mul_dvd_mul_left d hx) hp
    have hneb := theta_nebentypus_away hK hd x M g hx he
    have e := (induces_iff_thetaInduces (dvd_of_mul_left_dvd hp) g x.2.val D hneb χ).mp hi
    exact ⟨⟨⟨(J,d),hj⟩,x,rfl,e⟩,rfl,he⟩
  choose q hq using ex
  refine Nat.card_le_card_of_injective q ?_
  intro a b hab
  obtain ⟨ha,hg⟩ := hq a
  obtain ⟨hb,hh⟩ := hq b
  rw [hab] at ha hg
  have he := (hg.level_and_form hh).1
  have ep : a.val.1 = b.val.1 := Subtype.ext (Prod.ext (Subtype.ext he) (ha.trans hb.symm))
  apply Subtype.ext
  exact Sigma.ext ep (by
    obtain ⟨⟨p,g⟩,_⟩ := a
    obtain ⟨⟨p',g'⟩,_⟩ := b
    change p = p' at ep
    subst p'
    exact heq_of_eq (hg.eq hh))

/-- **Proposition 6.3, upper bound** for the actual CM subspace.
The modularity direction of Proposition 6.1 is unnecessary here. -/
theorem cm_upper (hr : RibetDivisibility) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ := by
  classical
  have hby (d : ℕ) (hd : d ∈ discSet N) :
      (Module.finrank ℂ (cmSubspaceBy N χ d) : ℤ) ≤
        classNum d * ∏ p ∈ N.primeFactors, EFactor N d χ p := by
    obtain ⟨⟨hdN,_⟩,hf⟩ := mem_discSet.mp hd
    obtain ⟨L,_,_,τ,hL,hdisc⟩ := quadratic_field hf
    rw [cmSubspaceBy,finrank_span_lrForm_image]
    exact (Int.ofNat_le.mpr (index_le_thetaIndex hr τ hL hdisc χ)).trans
      (thetaIndex_count τ hL hdisc hdN hχ).1
  have hc : Nat.card (cmIndex N χ) ≤ ∑ d ∈ discSet N, Nat.card (cmIndexBy N χ d) := by
    have : Fintype (LRIndex N 2) := Fintype.ofFinite _
    simp only [Nat.card_eq_card_toFinset]
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro x hx
    rw [Set.mem_toFinset] at hx
    obtain ⟨hind,d,hd,hcm⟩ := hx
    obtain ⟨L,_,_,τ,hL,hdisc⟩ := quadratic_field hd
    obtain ⟨y,hlev,_⟩ := hr L τ d hL hdisc _ x.2 hcm
    have hdN : d ∣ N := (dvd_of_mul_right_dvd hlev).trans (dvd_of_mul_left_dvd x.1.property)
    exact Finset.mem_biUnion.mpr ⟨d,mem_discSet.mpr ⟨⟨hdN,NeZero.ne N⟩,hd⟩,
      Set.mem_toFinset.mpr ⟨hind,hcm⟩⟩
  rw [finrank_cmSubspace,DimensionBridge.B]
  refine le_trans (show (Nat.card (cmIndex N χ) : ℤ) ≤
    ∑ d ∈ discSet N, (Nat.card (cmIndexBy N χ d) : ℤ) by exact_mod_cast hc) ?_
  apply Finset.sum_le_sum
  intro d hd
  have e := hby d hd
  rwa [cmSubspaceBy,finrank_span_lrForm_image] at e

end
end Paper60.CMBridgeWork.IdealCharacters
