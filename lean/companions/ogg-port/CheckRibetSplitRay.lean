import CheckRibetRay
import CheckRibetRational
import Paper60.CMBridgeWork.RaySplit

/-! # The general ray identity at a split Tate prime

The determinant on rational principal ideals forces the infinity type if,
at every finite precision, the ideal products factor on principal ideals
modulo f times a power of the chosen prime over p. No bound on that power
is needed. The split labellings at different precisions need not agree. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField Classical ModularForm

noncomputable section

namespace Ribet

local notation "ℚbar" => AlgebraicClosure ℚ

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

def principalValue (ι : ℂ ≃+* k) (ψ : U →* kˣ) (l : ℕ → Bool) (a : 𝓞 K) : k :=
  ι (primeProduct (weight hd κ ι ψ l) (span {a}) : ℂ)

/-- Although the coefficient isomorphism is abstract, its application to
the product for a fixed ideal depends on only finitely many bits. -/
theorem continuous_principalValue (ι : ℂ ≃+* k) (ψ : U →* kˣ) (a : 𝓞 K) :
    Continuous fun l ↦ principalValue hd κ ι ψ l a := by
  have hw (P : Ideal (𝓞 K)) : Continuous fun l ↦ ι (weight hd κ ι ψ l P : ℂ) := by
    let F : Bool → k := fun b ↦ ι (weight hd κ ι ψ (fun _ ↦ b) P : ℂ)
    exact (continuous_of_discreteTopology (f := F)).comp (continuous_apply (absNorm P))
  unfold principalValue primeProduct
  generalize UniqueFactorizationMonoid.normalizedFactors (span {a}) = S
  induction S using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Units.val_one, map_one]
    exact continuous_const
  | @cons P S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Units.val_mul, map_mul]
    exact (hw P).mul ih

def placeMap (ι : ℂ ≃+* k) (σ : K →+* ℂ) : 𝓞 K →+* k :=
  ι.toRingHom.comp (σ.comp (algebraMap (𝓞 K) K))

omit [NeZero (-(D : ℤ)).natAbs] in
/-- The nonarchimedean embedding selects a side of the split prime,
independently of the character and the finite quotients. -/
theorem exists_controlled_pair (ι : ℂ ≃+* k) (σ : K →+* ℂ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hs : kroneckerSym (-(D : ℤ)) p = 1) :
    ∃ P Q : Ideal (𝓞 K), pairAt p P Q ∧ ControlsNorm (placeMap ι σ) p P := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨Q, h⟩ := first_spec hK hD hp hs
  obtain ⟨hP,hQ,hn,eP,eQ,he⟩ := h
  have := hP.isMaximal (absNorm_eq_zero_iff.not.mp (eP.trans_ne hp.ne_zero))
  have := hQ.isMaximal (absNorm_eq_zero_iff.not.mp (eQ.trans_ne hp.ne_zero))
  rcases controlsNorm_or (placeMap ι σ) (Ideal.isCoprime_of_isMaximal hn) he with h | h
  · exact ⟨_, _, ⟨hP,hQ,hn,eP,eQ,he⟩, h⟩
  · exact ⟨_, _, ⟨hQ,hP,hn.symm,eQ,eP,he.trans (mul_comm _ _)⟩, h⟩

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ} {g : Newform N 2} {σ : K →+* ℂ}

/-- B controls the exceptional primes. M is the desired bound for the
theta level. Keeping them separate also gives a character when its
conductor can only be bounded by that of the residual representation. -/
theorem rayBound_at_of_finiteRayPrecision (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {M B : ℕ} [NeZero B] (hNB : N ∣ B) (hMB : M ∣ B)
    (hpN : p.Coprime (B * D)) {P Q f : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (hf : D * absNorm f ∣ M)
    (h : FiniteRayPrecision (span {((B * D * p : ℕ) : 𝓞 K)}) f P (principalValue hd κ ι ψ)) :
    RayBound σ hd κ M ι ψ := by
  obtain ⟨hP,hQ,hne,eP,eQ,he⟩ := hs
  have hp := Fact.out (p := p.Prime)
  have := hP.isMaximal (absNorm_eq_zero_iff.not.mp (eP.trans_ne hp.ne_zero))
  have := hQ.isMaximal (absNorm_eq_zero_iff.not.mp (eQ.trans_ne hp.ne_zero))
  have hlt : ‖(p : k)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] k), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hfM : absNorm f ∣ B * D :=
    ((dvd_mul_left _ _).trans (hf.trans hMB)).trans (dvd_mul_right _ _)
  have hr (l : ℕ → Bool) (n : ℕ) (hn : n ≠ 0) (hnc : n.Coprime (B * D * p))
      (hm : n ≡ 1 [MOD B * D]) : principalValue hd κ ι ψ l (n : 𝓞 K) = n := by
    rw [principalValue, rational_ray hd κ hg hK hD l hn
      (hnc.of_dvd_right (mul_dvd_mul (mul_dvd_mul hNB (dvd_refl D)) (dvd_refl p)))
      (hm.of_dvd (hNB.trans (dvd_mul_right _ _))) (hm.of_dvd (dvd_mul_left _ _)), map_natCast]
  obtain ⟨l, hl⟩ := exists_labels_of_finiteRayPrecision hp hpN hP eP
    (Ideal.isCoprime_of_isMaximal hne) he _ ht hlt hfM _
    (continuous_principalValue hd κ ι ψ) hr h
  let b := span {((B * D * p : ℕ) : 𝓞 K)}
  have hb : b ≤ P := by
    unfold b
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, he]
    exact Ideal.mul_le_right.trans Ideal.mul_le_left
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D : ℤ)).natAbs
  refine ⟨b, f, l, span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (NeZero.ne B) hD0) hp.ne_zero)),
    fun e ↦ hP.ne_top (top_unique (e ▸ hb)), ?_, hf, ?_⟩
  · exact (f.span_singleton_le_iff_mem).mpr
      (f.mem_of_dvd (Nat.cast_dvd_cast (hfM.trans (dvd_mul_right _ _))) (absNorm_mem f))
  · exact fun a ha hab haf ↦ ι.injective (hl a ha hab haf)

/-- Reduce the principal-ideal identity to a finite conductor assertion at
the chosen side of a split prime. Only the factor f away from p is charged
to the newform level. -/
theorem rayBound_of_finiteRayPrecision (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hpN : p.Coprime (N * D)) {P Q f : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (hf : D * absNorm f ∣ N)
    (h : FiniteRayPrecision (span {((N * D * p : ℕ) : 𝓞 K)}) f P (principalValue hd κ ι ψ)) :
    RayBound σ hd κ N ι ψ :=
  rayBound_at_of_finiteRayPrecision hd κ hg hK hD dvd_rfl dvd_rfl hpN hs ht hf h

#print axioms rayBound_at_of_finiteRayPrecision
#print axioms continuous_principalValue
#print axioms exists_controlled_pair
#print axioms rayBound_of_finiteRayPrecision

end Ribet
end
end Paper60.OggPort
