import CheckRibetTate
import Paper60.CMBridgeWork.RibetRay

/-! # The ideal products determined by the Tate character

Fix one arithmetic Frobenius at each rational prime. At split primes
the two possible labels of the primes above it differ by a single bit.
At inert primes the value is forced by the square of Frobenius.
The resulting assignments work for every labelling, and require no
reciprocity law to match the good Euler factors. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField
open scoped Classical

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]

namespace Ribet

private theorem frob_spec (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ s : Gal, ∃ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt s ℓ := by
  obtain ⟨A,s,hA,hs⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ,hℓ⟩
  exact ⟨s,A,hA,hs⟩

def frob (ℓ : ℕ) : Gal := if h : ℓ.Prime then (frob_spec ℓ h).choose else 1

theorem frob_good {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt (frob ℓ) ℓ := by
  rw [frob,dite_eq_left hℓ]
  exact (frob_spec ℓ hℓ).choose_spec

def pairAt (ℓ : ℕ) (P Q : Ideal (𝓞 K)) : Prop :=
  P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ absNorm P = ℓ ∧ absNorm Q = ℓ ∧
    span {(ℓ : 𝓞 K)} = P * Q

def first (K : Type) [Field K] [NumberField K] (ℓ : ℕ) : Ideal (𝓞 K) :=
  if h : ∃ P Q : Ideal (𝓞 K), pairAt ℓ P Q then h.choose else ⊥

theorem first_spec (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : kroneckerSym (-(D : ℤ)) ℓ = 1) :
    ∃ Q, pairAt ℓ (first K ℓ) Q := by
  have h : ∃ P Q : Ideal (𝓞 K), pairAt ℓ P Q :=
    split_prime_ideals hK hD hℓ (by simp [DimensionBridge.splitType,hs])
  rw [first,dite_eq_left h]
  exact h.choose_spec

variable (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

theorem sq_mem (s : Gal) : s * s ∈ U := by
  rw [MonoidHom.mem_ker,map_mul,Int.units_mul_self]

def other : Gal := (cmSign_surj_neg hd κ
  (by have := NeZero.ne (-(D : ℤ)).natAbs; simp at this; omega)).choose

theorem other_outside : other hd κ ∉ U := by
  have e : cmSign hd κ (other hd κ) = -1 := (cmSign_surj_neg hd κ
    (by have := NeZero.ne (-(D : ℤ)).natAbs; simp at this; omega)).choose_spec
  rw [MonoidHom.mem_ker,e]
  decide

def conjugate (s : U) : U :=
  ⟨_, Subgroup.Normal.conj_mem _ s.property (other hd κ)⟩

/-- Only the values at nonzero prime ideals of residue characteristic
prime to D are used. A choice of bit per split prime permits both orders. -/
def weight (ι : ℂ ≃+* k) (ψ : U →* kˣ) (flip : ℕ → Bool) (P : Ideal (𝓞 K)) : ℂˣ :=
  let n := absNorm P
  let s := if hs : n.Prime ∧ frob n ∈ U then
    let r : U := ⟨frob n,hs.2⟩
    if decide (P = first K n) = flip n then r else conjugate hd κ r
  else ⟨_,sq_mem hd κ (frob n.sqrt)⟩
  Units.map ι.symm.toMonoidHom (ψ s)

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}

theorem weight_split (flip : ℕ → Bool) {P : Ideal (𝓞 K)}
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : frob ℓ ∈ U) (hn : absNorm P = ℓ) :
    ι (weight hd κ ι ψ flip P : ℂ) =
      (ψ (if decide (P = first K ℓ) = flip ℓ then ⟨_,hs⟩
          else conjugate hd κ ⟨_,hs⟩) : k) := by
  simp only [weight,hn,dite_eq_left (And.intro hℓ hs),Units.coe_map]
  exact ι.apply_symm_apply _

theorem weight_inert (flip : ℕ → Bool) {P : Ideal (𝓞 K)}
    {ℓ : ℕ} (hn : absNorm P = ℓ ^ 2) :
    ι (weight hd κ ι ψ flip P : ℂ) =
      (ψ ⟨_,sq_mem hd κ (frob ℓ)⟩ : k) := by
  have hn' : ¬ (ℓ ^ 2).Prime := Nat.Prime.not_prime_pow le_rfl
  have h : ¬ ((ℓ ^ 2).Prime ∧ frob (ℓ ^ 2) ∈ U) := fun h ↦ hn' h.1
  have hs : (ℓ^2).sqrt = ℓ := by rw [pow_two,Nat.sqrt_eq]
  simp only [weight,hn,dite_eq_right h,hs,Units.coe_map]
  exact ι.apply_symm_apply _

theorem weight_pair (flip : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : frob ℓ ∈ U)
    {Q : Ideal (𝓞 K)} (h : pairAt ℓ (first K ℓ) Q) :
    let P := first K ℓ
    let x := ι (weight hd κ ι ψ flip P : ℂ)
    let y := ι (weight hd κ ι ψ flip Q : ℂ)
    let a : k := ψ ⟨_,hs⟩
    let b : k := ψ (conjugate hd κ ⟨_,hs⟩)
    a + b = x + y ∧ a * b = x * y := by
  obtain ⟨_,_,hne,hP,hQ,_⟩ := h
  dsimp only
  rw [weight_split hd κ flip hℓ hs hP,weight_split hd κ flip hℓ hs hQ]
  cases he : flip ℓ <;> simp [Ne.symm hne,add_comm,mul_comm]

/-- Any labelling gives the right good Euler factors as soon as the
principal-ideal test passes. In particular b may include the auxiliary p. -/
theorem match_of_ray {g : Newform N 2} (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    {σ : K →+* ℂ} (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {b f : Ideal (𝓞 K)} (hb : b ≠ ⊥) (ht : b ≠ ⊤) (hle : b ≤ f)
    {flip : ℕ → Bool} (hr : RayRelation σ b f (weight hd κ ι ψ flip)) :
    ∃ ξ : HeckeChar K σ f, MatchesAway g ξ := by
  obtain ⟨ξ,he⟩ := hr.realize hb ht hle
  refine ⟨ξ,(matchesAway_iff_trace_det hK hD g ξ).mpr ⟨insert p (absNorm b).primeFactors,
    fun ℓ hℓ hc hℓD hS ↦ ?_⟩⟩
  have hN := hℓ.coprime_iff_not_dvd.mp hc
  rw [Finset.mem_insert,not_or] at hS
  have hcop := hℓ.coprime_iff_not_dvd.mpr (fun h ↦
    hS.2 (Nat.mem_primeFactors.mpr ⟨hℓ,h,absNorm_eq_zero_iff.not.mpr hb⟩))
  obtain ⟨A,hA,hF⟩ := frob_good hℓ
  have hs := cmSign_frobenius hd κ hℓ (by simpa) A hA _ hF
  change qCoeff g.toCuspForm ℓ = _ ∧ _
  rw [← g.dirichletLift_apply_of_coprime hc,mul_comm (g.dirichletLift _)]
  rcases Int.units_eq_one_or (cmSign hd κ (frob ℓ)) with h | h
  · have hs' : kroneckerSym (-(D : ℤ)) ℓ = 1 := by rw [← hs,h]; rfl
    have hu := MonoidHom.mem_ker.mpr h
    obtain ⟨Q,hQ⟩ := first_spec hK hD hℓ hs'
    have hw := weight_pair hd κ (ι := ι) (ψ := ψ) flip hℓ hu hQ
    obtain ⟨hp,hq,hne,np,nq,hfac⟩ := hQ
    have e (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hn : absNorm P = ℓ) :
        ξ.toFun P = weight hd κ ι ψ flip P :=
      he P hp (absNorm_eq_zero_iff.not.mp (hn.trans_ne hℓ.ne_zero))
        (prime_away_of_norm (hn.symm ▸ hcop))
    obtain ⟨htr,hdet⟩ := hg.split ℓ hℓ hN hS.1 A hA _ hF hu _ (other_outside hd κ)
      (conjugate hd κ ⟨_,hu⟩).property
    rw [thetaCoeff_split_prime ξ hℓ _ Q hp hq hne np nq hfac,hs',Int.cast_one,one_mul,
      hfac,ξ.map_mul,e _ hp np,e _ hq nq]
    refine ⟨ι.injective ?_,ι.injective ?_⟩
    · rw [map_add]
      exact htr.trans hw.1
    · rw [map_mul,map_natCast,map_mul]
      exact hdet.trans hw.2
  · have hs' : kroneckerSym (-(D : ℤ)) ℓ = -1 := by rw [← hs,h]; rfl
    have hu : frob ℓ ∉ U := by rw [MonoidHom.mem_ker,h]; decide
    obtain ⟨hp,hn⟩ := inert_prime_ideal hK hD hℓ (by simp [DimensionBridge.splitType,hs'])
    have e := he _ hp (absNorm_eq_zero_iff.not.mp (hn.trans_ne (pow_ne_zero _ hℓ.ne_zero)))
      (prime_away_of_norm (by rw [hn]; exact hcop.pow_left 2))
    obtain ⟨htr,hdet⟩ := hg.inert ℓ hℓ hN hS.1 A hA _ hF hu (sq_mem hd κ _)
    rw [thetaCoeff_inert_prime ξ hℓ hp hn,hs',Int.cast_neg,Int.cast_one,neg_one_mul,e]
    refine ⟨ι.injective ?_,ι.injective ?_⟩
    · rw [map_zero]
      exact htr
    · rw [map_mul,map_natCast,map_neg,weight_inert hd κ flip hn]
      exact hdet

#print axioms weight_pair
#print axioms weight_inert
#print axioms match_of_ray

end Ribet
end
end Paper60.OggPort
