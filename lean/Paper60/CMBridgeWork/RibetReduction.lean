import Paper60.CMBridgeWork.HeckeCharCount
import Paper60.CMBridgeWork.ThetaMultiplicity
import Paper60.CMBridgeWork.ThetaUniqueness

/-! # Proposition 6.1 and the count in Proposition 6.3

Only two existence assertions remain in the full theta correspondence.
Neither the finite count nor the equality of nebentypus nor uniqueness is
an input below. The converse needs only the matching of Euler factors
away from finitely many primes. With theta modularity, even the level
of the character can be recovered. An upper bound requires only the
CM-to-theta direction with a divisibility bound (see RibetBound). -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open DimensionBridge
variable {N D : ℕ}

open TauCeti HeckeRing.GL2

/-- Positive Fourier coefficient sequences of primitive theta series at exact
level M and given nebentypus, without imposing modularity. -/
def thetaSeries (σ : K →+* ℂ) (D : ℕ) (M : ℕ+) (χ : (ZMod N)ˣ →* ℂˣ) : Set (ℕ+ → ℂ) :=
  Set.range fun x : {x : PrimChar K σ // (M : ℕ) = D * absNorm x.1 ∧
      ThetaInduces x.2.val D N χ} ↦ fun n : ℕ+ ↦ thetaCoeff x.val.2.val n

/-- The count already holds for distinct *series*, without either direction of
the modularity theorem. -/
theorem thetaSeries_count (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : DimensionBridge.IsEvenChar χ) (M : ℕ+) (hM : (M : ℕ) ∣ N) :
    (Nat.card (thetaSeries σ D M χ) : ℤ) ≤ classNum D * idealSum N D χ M ∧
    (4 < D → (Nat.card (thetaSeries σ D M χ) : ℤ) = classNum D * idealSum N D χ M) := by
  let X := {x : PrimChar K σ //
    (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.val D N χ}
  let c : X → (ℕ+ → ℂ) := fun x n ↦ thetaCoeff x.val.2.val n
  have hn (x : X) : x.val.1 ≠ ⊥ := by
    intro h
    exact M.property.ne' (by change (M : ℕ) = 0; rw [x.property.1,h,absNorm_bot,mul_zero])
  have hi : Function.Injective c := by
    intro x y he
    exact Subtype.ext (primitive_eq_of_coefficients hK hd _ _ (hn x) (hn y)
      (fun p hp ↦ ⟨congrFun he ⟨p,hp.pos⟩,congrFun he ⟨p^2,pow_pos hp.pos _⟩⟩))
  have eq : Nat.card (thetaSeries σ D M χ) = Nat.card X :=
    (Nat.card_congr (Equiv.ofInjective c hi)).symm
  rw [eq]
  exact heckeCharCount σ hK hd (hd ▸ Multiquadratic.isFundamentalDiscr_discr hK) N χ hχ M hM

/-- The forward existence assertion of Proposition 6.1. -/
def ThetaModularity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (x : PrimChar K σ) (M : ℕ+), (M : ℕ) = D * absNorm x.1 →
      ∃ g : Newform M 2, IsThetaOf g x.2.val

/-- The converse existence assertion of Proposition 6.1. No uniqueness,
nebentypus formula, or count is assumed. -/
def RibetExistence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (M : ℕ+) (g : Newform M 2), CMThetaForms.HasCMBy g D →
      ∃ x : PrimChar K σ, (M : ℕ) = D * absNorm x.1 ∧ IsThetaOf g x.2.val

/-- The good-prime converse. The conductor is allowed to be unknown, and we
do not assume any equality at bad primes. -/
def RibetAway : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (M : ℕ+) (g : Newform M 2), CMThetaForms.HasCMBy g D →
      ∃ x : PrimChar K σ, x.1 ≠ ⊥ ∧ MatchesAway g x.2.val

/-- The same converse with the conductor formula, for the one-sided bound. -/
def RibetAwayAtLevel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (M : ℕ+) (g : Newform M 2), CMThetaForms.HasCMBy g D →
      ∃ x : PrimChar K σ, (M : ℕ) = D * absNorm x.1 ∧ MatchesAway g x.2.val

theorem RibetExistence.atLevel (hr : RibetExistence) : RibetAwayAtLevel := by
  intro K _ _ σ D hK hd M g hg
  obtain ⟨x,hx,he⟩ := hr K σ D hK hd M g hg
  exact ⟨x,hx,matchesAway_of_isThetaOf he⟩

/-- Recover both the level and the complete Fourier series from agreement of
Euler factors outside a finite set and the forward modularity theorem. -/
theorem ribetExistence_of_away (ht : ThetaModularity) (hr : RibetAway) : RibetExistence := by
  intro K _ _ σ D hK hd M g hg
  obtain ⟨x,hx,he⟩ := hr K σ D hK hd M g hg
  have hD : Int.IsFundamentalDiscr (-(D : ℤ)) := hd ▸ Multiquadratic.isFundamentalDiscr_discr hK
  have hd0 : D ≠ 0 := fun h ↦ hD.ne_zero (by simp [h])
  let L : ℕ+ := ⟨D * absNorm x.1, Nat.pos_of_ne_zero
    (mul_ne_zero hd0 (absNorm_eq_zero_iff.not.mpr hx))⟩
  obtain ⟨f,hf⟩ := ht K σ D hK hd x L rfl
  obtain ⟨e,ef⟩ := he.level_and_form (matchesAway_of_isThetaOf hf)
  refine ⟨x,e,fun n ↦ ?_⟩
  unfold IsThetaOf at hf
  rw [ef]
  exact hf n

theorem quadratic_field (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : K →+* ℂ),
      Module.finrank ℚ K = 2 ∧ discr K = -(D : ℤ) := by
  have : NeZero D := ⟨fun h ↦ hD.ne_zero (by simp [h])⟩
  let L := QuadraticAlgebra ℚ (Int.cast (-(D : ℤ))) 0
  exact ⟨L,inferInstance,inferInstance,(IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom,
    QuadraticAlgebra.finrank_eq_two _ _, (QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr (D := -(D : ℤ))).mpr hD⟩

/-- **Proposition 6.1, nebentypus.** Every newform with the given theta coefficients
has character n ↦ ε(n) ξ((n))/n. -/
theorem theta_nebentypus_away (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (x : PrimChar K σ) (M : ℕ+) (g : Newform M 2) (hlev : D * absNorm x.1 ∣ (M : ℕ))
    (hg : MatchesAway g x.2.val) : ThetaInduces x.2.val D M g.χ :=
  thetaInduces_of_prime_thetaCoeff hK hd x M g hlev hg fun _ hp hpM ↦
    thetaCoeff_prime_sq_sub_thetaCoeff_sq hK hd x.2.val hp
      (fun h ↦ hpM (h.trans (dvd_of_mul_right_dvd hlev)))

theorem theta_nebentypus (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (x : PrimChar K σ) (M : ℕ+) (g : Newform M 2) (hlev : (M : ℕ) = D * absNorm x.1)
    (hg : IsThetaOf g x.2.val) : ThetaInduces x.2.val D M g.χ :=
  theta_nebentypus_away hK hd x M g (dvd_of_eq hlev.symm) (matchesAway_of_isThetaOf hg)

theorem heckeRibet (ht : ThetaModularity) (hr : RibetExistence)
    (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) :
    HeckeRibet K σ D where
  exists_theta := ht K σ D hK hd
  neben := theta_nebentypus hK hd
  classify := by
    intro M g hg
    obtain ⟨x,hx⟩ := hr K σ D hK hd M g hg
    exact ⟨x,hx,fun y hy ↦ unique_theta_character hK hd g y x hy hx⟩

theorem cmInputs (ht : ThetaModularity) (hr : RibetExistence) : BridgeAssembly.CMInputs := by
  intro D hD
  obtain ⟨L,_,_,τ,hL,hd⟩ := quadratic_field hD
  exact ⟨L,_,_,τ,hL,hd,heckeRibet ht hr τ hL hd,heckeCharCount τ hL hd hD⟩

/-- **Exact newform count up to the two existence theorems of Proposition 6.1.** -/
theorem ribetHeckeCount (ht : ThetaModularity) (hr : RibetExistence) :
    DimensionBridge.RibetHeckeCount :=
  BridgeAssembly.ribetHeckeCount_of_cmInputs (cmInputs ht hr)

theorem ribetHeckeCount_of_away (ht : ThetaModularity) (hr : RibetAway) :
    DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount ht (ribetExistence_of_away ht hr)

/-- **Upper bound** for CM newforms from the good-prime converse alone.
Injectivity uses strong multiplicity one. -/
theorem ribet_upper (hr : RibetAwayAtLevel) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : DimensionBridge.IsEvenChar χ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (M : ℕ+) (hM : (M : ℕ) ∣ N) :
    (Nat.card {g : Newform M 2 // DimensionBridge.Induces g hM χ ∧
        DimensionBridge.HasCMBy g D} : ℤ) ≤ classNum D * idealSum N D χ M := by
  obtain ⟨L,_,_,τ,hL,hd⟩ := quadratic_field hD
  let S : Shapes L N D := fun p ↦
    Classical.choice (quadratic_shape hL hd (Nat.prime_of_mem_primeFactors p.property))
  have := finite_level S τ χ hM
  let A := {g : Newform M 2 // DimensionBridge.Induces g hM χ ∧ DimensionBridge.HasCMBy g D}
  let B := {x : PrimChar L τ // (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.val D N χ}
  have ex (g : A) : ∃ x : B, MatchesAway g.val x.val.2.val := by
    obtain ⟨x,hlev,hg⟩ := hr L τ D hL hd M g.val g.property.2
    have e := theta_nebentypus_away hL hd x M g.val (dvd_of_eq hlev.symm) hg
    exact ⟨⟨x,hlev,(induces_iff_thetaInduces hM g.val x.2.val D e χ).mp g.property.1⟩,hg⟩
  choose q hq using ex
  have hi : Function.Injective q := by
    intro g g' e
    have hg := hq g
    rw [e] at hg
    exact Subtype.ext (hg.eq (hq g'))
  refine le_trans ?_ ((heckeCharCount τ hL hd hD) N χ hχ M hM).1
  exact_mod_cast Nat.card_le_card_of_injective q hi

end
end Paper60.CMBridgeWork.IdealCharacters
