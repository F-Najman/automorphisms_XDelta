import Paper60.CMBridgeWork.ThetaForwardEigen
import Paper60.CMBridgeWork.RibetEuler
import Paper60.CharacterHeckeWork.CM570.SelfTwist
import TauCeti.NumberTheory.ModularForms.Newforms.Associated

/-! # The forward implication of Proposition 6.1 from cusp membership and the converse bound

A cusp form with the theta expansion gives a primitive associate at a divisor of
the expected level. Its self-twist restores CM even at the finitely many
omitted good primes. The converse bound then forces equality of the levels
by uniqueness of the primitive Hecke character.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open Paper60.CharacterHeckeWork.CM570
open scoped NumberField MatrixGroups ModularForm

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)}
variable {D M : ℕ} [NeZero M]

/-- At arbitrary nebentypus vanishing at all but finitely many inert good
primes already implies vanishing at every inert good prime. -/
theorem hasCMBy_of_inert_away (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (g : Newform M 2) (S : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p.Coprime M → p ∉ S → kroneckerSym (-(D : ℤ)) p = -1 →
      (qExpansion 1 g.toCuspForm).coeff p = 0) : HasCMBy g D := by
  have : NeZero D := neZero_of_fundamental hD
  have htw : ⇑g.toCuspForm = ⇑(g.primitiveTwist (cmChar hD)).toCuspForm := by
    refine (g.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist (cmChar hD) g
      (L := M * (-(D : ℤ)).natAbs) (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_left _ _)
      ?_ (S := S) ?_).2
    · ext u
      simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.pow_apply, MonoidHom.comp_apply,
        Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, cmChar_unit_sq, mul_one]
    · intro p hp hpL hpS
      obtain ⟨hpM,hpD⟩ := Nat.coprime_mul_iff_right.mp hpL
      rw [cmChar_natCast]
      rcases kroneckerSym_trichotomy (-(D : ℤ)) p with hz | ho | hn
      · have hu := cmChar_unit_ne_zero hD (ZMod.unitOfCoprime p hpD)
        rw [ZMod.coe_unitOfCoprime, cmChar_natCast, hz, Int.cast_zero] at hu
        exact (hu rfl).elim
      · rw [ho, Int.cast_one, one_mul]
      · rw [h p hp hpM hpS hn, mul_zero]
  intro p hp hpM hk
  have hc : p.Coprime (-(D : ℤ)).natAbs := by
    have hg : (-(D : ℤ)).gcd p = 1 := by
      by_contra he
      have := kroneckerSym_eq_zero_iff.mpr he
      rw [hk] at this
      contradiction
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] at hg
    exact Nat.coprime_iff_gcd_eq_one.mpr hg
  refine g.qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq (cmChar hD) htw.symm hp
    (hp.coprime_iff_not_dvd.mpr hpM) hc ?_
  rw [cmChar_natCast, hk]
  norm_num

/-- A newform agreeing with the theta series outside a finite set has CM,
regardless of the relation between the two levels. -/
theorem MatchesAway.hasCMBy (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    {ξ : HeckeChar K σ f} {g : Newform M 2} (hg : MatchesAway g ξ) : HasCMBy g D := by
  obtain ⟨S,hS⟩ := hg
  refine hasCMBy_of_inert_away (hd ▸ Multiquadratic.isFundamentalDiscr_discr hK) g S
    fun p hp hpM hpS hk ↦ ?_
  rw [(hS p hp hpM hpS).1]
  exact thetaCoeff_prime_eq_zero hK ξ hp (by rw [hd]; exact hk)

/-- **An unconditional reduction to a divisor of the predicted level.**
From a Γ₁ cusp expansion alone, find a CM newform at a divisor of the level
matching all coefficients prime to the level. If there is no drop of level,
all coefficients agree. This also applies to imprimitive characters. -/
theorem theta_newform_at_divisor (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) {ξ : HeckeChar K σ f} (hM : M = D * absNorm f)
    {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2}
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n) :
    ∃ (L : ℕ) (_ : NeZero L) (g : Newform L 2), L ∣ M ∧ HasCMBy g D ∧ MatchesAway g ξ ∧
      (∀ n : ℕ+, (n : ℕ).Coprime M → (qExpansion 1 g.toCuspForm).coeff n = thetaCoeff ξ n) ∧
      (L = M → IsThetaOf g ξ) := by
  obtain ⟨G,he,-,h₁⟩ := theta_eigenform hK hd hM hF
  let A := G.toEigenformAwayFromLevel
  have ha : A.toCuspForm = F := he
  have hnorm : (qExpansion 1 A.toCuspForm).coeff 1 = 1 := h₁
  obtain ⟨L,hL0,hL,g,hχ,hp,-,-⟩ := A.exists_newform_mem_span_levelRaise
  have hgood (n : ℕ+) (hn : (n : ℕ).Coprime M) :
      (qExpansion 1 g.toCuspForm).coeff n = thetaCoeff ξ n := by
    have hc := hn.coprime_dvd_right hL
    rw [g.qExpansion_coeff_eq_eigenvalue n hc, ← hF n, ← ha,
      A.qExpansion_coeff_eq_eigenvalue hnorm n hn]
    exact EigenformAwayFromLevel.eigenvalue_eq_of_comp_unitsMap_eq_of_forall_prime
      g.toEigenformAwayFromLevel A hL hχ hp n hc hn
  have hmatch : MatchesAway g ξ := by
    refine ⟨M.primeFactors, fun p hpr _ hpM ↦ ?_⟩
    have hc : p.Coprime M := hpr.coprime_iff_not_dvd.mpr fun h ↦
      hpM (Nat.mem_primeFactors.mpr ⟨hpr,h,NeZero.ne M⟩)
    exact ⟨hgood ⟨p,hpr.pos⟩ hc, hgood ⟨p^2,pow_pos hpr.pos _⟩ (hc.pow_left 2)⟩
  refine ⟨L,hL0,g,hL,hmatch.hasCMBy hK hd,hmatch,hgood,fun h ↦ ?_⟩
  subst L
  have hgχ : g.χ = A.χ := by simpa only [ZMod.unitsMap_self, MonoidHom.comp_id] using hχ
  have hline := g.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul
    (F := A.toCuspForm) (hgχ ▸ A.mem_charSpace) fun p hpr hpM ↦ by
      rw [hp p hpr hpM]
      exact A.heckeTCuspNat_eq_eigenvalue_smul hpr hpM
  rw [hnorm, one_smul, ha] at hline
  intro n
  rw [← hline]
  exact hF n

/-- The converse divisibility assertion forces the expected level of any
newform matching a primitive character to divide its actual level. -/
theorem MatchesAway.expectedLevel_dvd (hr : RibetDivisibility)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    {x : PrimChar K σ} (hx : x.1 ≠ ⊥) {g : Newform M 2}
    (hg : MatchesAway g x.2.val) : D * absNorm x.1 ∣ M := by
  obtain ⟨y,hy,hg'⟩ := hr K σ D hK hd ⟨M,NeZero.pos _⟩ g (hg.hasCMBy hK hd)
  have hy0 : y.1 ≠ ⊥ := by
    intro hy0
    rw [hy0,absNorm_bot,mul_zero] at hy
    exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hy)
  rw [hg.unique_character hK hd hx hy0 hg']
  exact hy

/-- The analytic task for the forward direction. No Hecke equations,
nebentypus transformation or newness is included. -/
def ThetaCuspForms : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (x : PrimChar K σ) (M : ℕ+), (M : ℕ) = D * absNorm x.1 →
      ∃ F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff x.2.val n

/-- The forward implication of Proposition 6.1 follows from plain cusp-form
membership and the same converse bound as in Proposition 6.3. -/
theorem ThetaCuspForms.modularity (ht : ThetaCuspForms) (hr : RibetModulus) :
    ThetaModularity := by
  intro L _ _ τ d hL hd x N hN
  obtain ⟨F,hF⟩ := ht L τ d hL hd x N hN
  obtain ⟨J,hJ0,g,hJ,-,hg,-,hfull⟩ := theta_newform_at_divisor hL hd hN hF
  have hx : x.1 ≠ ⊥ := by
    intro hz
    exact N.property.ne' (by change (N : ℕ) = 0; rw [hN,hz,absNorm_bot,mul_zero])
  have he : J = (N : ℕ) := Nat.dvd_antisymm hJ
    (hN ▸ hg.expectedLevel_dvd hr.divisibility hL hd hx)
  subst J
  exact ⟨g,hfull rfl⟩

theorem RibetModulus.unramified (hr : RibetModulus) : RibetUnramified := by
  intro L _ _ τ d hL hd J g hg
  obtain ⟨a,ξ,ha,he⟩ := hr L τ d hL hd J g hg
  refine ⟨a,ξ,fun hz ↦ J.property.ne' (Nat.eq_zero_of_zero_dvd ?_),he⟩
  rwa [hz,absNorm_bot,mul_zero] at ha

/-- **Proposition 6.1.** The two inputs are cusp membership on Γ₁ and the
converse on good Euler factors with `D * absNorm f` dividing the level. -/
theorem heckeRibet_of_cuspForms (ht : ThetaCuspForms) (hr : RibetModulus)
    (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) :
    HeckeRibet K σ D := by
  have hm := ht.modularity hr
  exact heckeRibet hm (ribetExistence_of_away hm hr.unramified.away) σ hK hd

/-- The same two inputs give the count of actual CM newforms in Proposition 6.3. -/
theorem ribetHeckeCount_of_cuspForms (ht : ThetaCuspForms) (hr : RibetModulus) :
    DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_away (ht.modularity hr) hr.unramified.away

/-- Equivalence with the existing statement of Proposition 6.1, including
the original full-series conclusion in both directions. -/
theorem heckeRibet_iff_cuspForms_and_modulus :
    (∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
      Module.finrank ℚ K = 2 → discr K = -(D : ℤ) → HeckeRibet K σ D) ↔
      ThetaCuspForms ∧ RibetModulus := by
  constructor
  · intro h
    constructor
    · intro L _ _ τ d hL hd x N hN
      obtain ⟨g,hg⟩ := (h L τ d hL hd).exists_theta x N hN
      exact ⟨g.toCuspForm,hg⟩
    · intro L _ _ τ d hL hd J g hg
      obtain ⟨x,⟨hx,he⟩,-⟩ := (h L τ d hL hd).classify J g hg
      exact ⟨x.1,x.2.val,dvd_of_eq hx.symm,matchesAway_of_isThetaOf he⟩
  · rintro ⟨ht,hr⟩ L _ _ τ d hL hd
    exact heckeRibet_of_cuspForms ht hr τ hL hd

end

end Paper60.CMBridgeWork.IdealCharacters
