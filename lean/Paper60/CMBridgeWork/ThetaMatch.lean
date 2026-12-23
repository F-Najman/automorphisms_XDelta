import Paper60.CMBridgeWork.ThetaPrimitiveLevel

/-! # The level of a newform matching a theta series

Matching outside a finite set identifies the newform with the primitive
associate of the theta eigenform. This gives one divisibility of levels
and recovers every coefficient coprime to the predicted level. The other
divisibility then gives equality of the complete expansions.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2 UpperHalfPlane
open scoped NumberField

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {g : Newform N 2} {ξ : HeckeChar K σ f}

/-- Strong multiplicity one transfers the level and the expansion of the
primitive associate to any matching newform, even for imprimitive `ξ`. -/
theorem MatchesAway.level_and_coefficients (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) :
    N ∣ D * absNorm f ∧
      (∀ n : ℕ+, (n : ℕ).Coprime (D * absNorm f) →
        (qExpansion 1 g.toCuspForm).coeff n = thetaCoeff ξ n) ∧
      (N = D * absNorm f → IsThetaOf g ξ) := by
  have hd0 : D ≠ 0 := fun h ↦ discr_ne_zero K (by simp [hd,h])
  have : NeZero (D * absNorm f) := ⟨mul_ne_zero hd0 (absNorm_eq_zero_iff.not.mpr hf)⟩
  obtain ⟨L,hL0,G,hL,-,hG,hgood,hfull⟩ :=
    exists_theta_newform_at_divisor hK hd ξ (M := D * absNorm f) rfl
  have e := (hG.level_and_form hg).1
  subst L
  rw [hG.eq hg] at hgood hfull
  exact ⟨hL,hgood,hfull⟩

/-- The actual newform level divides the level of any matching theta series. -/
theorem MatchesAway.level_dvd (hg : MatchesAway g ξ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) : N ∣ D * absNorm f :=
  (hg.level_and_coefficients hK hd hf).1

/-- For a match away from finitely many primes, reverse divisibility is
equivalent to the exact level and the complete theta expansion. -/
theorem MatchesAway.dvd_level_iff (hg : MatchesAway g ξ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) :
    D * absNorm f ∣ N ↔ N = D * absNorm f ∧ IsThetaOf g ξ := by
  obtain ⟨hN,-,hfull⟩ := hg.level_and_coefficients hK hd hf
  exact ⟨fun h ↦ let e := Nat.dvd_antisymm hN h; ⟨e,hfull e⟩, fun h ↦ dvd_of_eq h.1.symm⟩

/-- Every primitive match of squarefree predicted level has that exact level
and agrees at all positive Fourier indices. -/
theorem MatchesAway.exact_of_squarefree_level (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hp : ξ.IsPrimitive)
    (hs : Squarefree (D * absNorm f)) : N = D * absNorm f ∧ IsThetaOf g ξ := by
  have : NeZero (D * absNorm f) := ⟨hs.ne_zero⟩
  obtain ⟨G,hG⟩ := theta_newform_of_squarefree_level hK hd ⟨f,ξ,hp⟩ rfl hs
  obtain ⟨e,ef⟩ := hg.level_and_form (matchesAway_of_isThetaOf hG)
  exact ⟨e,fun n ↦ by rw [ef]; exact hG n⟩

/-- The converse bound splits into existence of primitive matches with
unrestricted conductor and exact newness at their predicted levels. -/
theorem ribetModulus_iff_away_and_modularity :
    RibetModulus ↔ RibetAway ∧ ThetaModularity := by
  refine ⟨fun hr ↦ ⟨hr.unramified.away,thetaCuspForms.modularity hr⟩, ?_⟩
  rintro ⟨ha,ht⟩ L _ _ τ d hL hd M G hG
  obtain ⟨x,hx,he⟩ := (ribetExistence_of_away ht ha).atLevel L τ d hL hd M G hG
  exact ⟨x.1,x.2.val,dvd_of_eq hx.symm,he⟩

/-- The only additional level comparison needed after existence of
primitive matches concerns nonsquarefree predicted levels. -/
theorem ribetModulus_iff_away_and_nonsquarefree :
    RibetModulus ↔ RibetAway ∧
      ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
        Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
        ∀ (M : ℕ+) (g : Newform M 2) (x : PrimChar K σ), x.1 ≠ ⊥ →
          MatchesAway g x.2.val → ¬Squarefree (D * absNorm x.1) →
          (M : ℕ) = D * absNorm x.1 := by
  constructor
  · intro hr
    refine ⟨hr.unramified.away,?_⟩
    intro L _ _ τ d hL hd M G x hx hg _
    exact Nat.dvd_antisymm (hg.level_dvd hL hd hx) (hg.expectedLevel_dvd hr.divisibility hL hd hx)
  · rintro ⟨ha,hlevel⟩ L _ _ τ d hL hd M G hG
    obtain ⟨x,hx,hg⟩ := ha L τ d hL hd M G hG
    refine ⟨x.1,x.2.val,dvd_of_eq (Eq.symm ?_),hg⟩
    by_cases hs : Squarefree (d * absNorm x.1)
    · exact (hg.exact_of_squarefree_level hL hd x.2.property hs).1
    exact hlevel L τ d hL hd M G x hx hg hs

end Paper60.CMBridgeWork.IdealCharacters
