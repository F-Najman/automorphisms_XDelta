import CheckRibetResidual
import CheckRibetEquivalence

/-! # A matching Hecke character before the sharp conductor inequality

At a split prime p larger than N² unramifiedness on the opposite side
suffices to construct the matching primitive character. Its conductor
norm divides the prime-to-p part of the norm of the conductor of the
residual field. This bound does not assume any estimate at primes of N.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 NumberField Ideal CMThetaForms TauCeti
open TauCeti.ClassFieldTheory
open scoped NumberField Classical ModularForm

noncomputable section

namespace Ribet

local notation "ℚbar" => AlgebraicClosure ℚ

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2}

variable {σ : K →+* ℂ}

open scoped Nat

/-- No hypothesis on the exponents at the bad primes. -/
theorem rayBound_of_opposite (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hlarge : N ^ 2 < p) (hc : p.Coprime (N * D)) {P Q : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (hu : UnramifiedOpposite hd κ ψ Q)
    {R : IntermediateField K ℚbar} [FiniteDimensional K R] [NumberField R]
    [IsAbelianGalois K R] (hR : CutsOut hd κ ψ 1 R) :
    RayBound σ hd κ (D * ordCompl[p] (absNorm (abelianConductor K R).finitePart)) ι ψ := by
  let c := absNorm (abelianConductor K R).finitePart
  have hc0 : c ≠ 0 := NeZero.ne _
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D:ℤ)).natAbs
  have hp := Fact.out (p := p.Prime)
  let M := D * ordCompl[p] c
  have hm : M ≠ 0 := mul_ne_zero hD0 (Nat.ordCompl_pos p hc0).ne'
  let B := N * M
  have : NeZero B := ⟨mul_ne_zero (NeZero.ne N) hm⟩
  obtain ⟨hn,hdp⟩ := Nat.coprime_mul_iff_right.mp hc
  have hb : p.Coprime (B * D) :=
    (hn.mul_right (hdp.mul_right (Nat.coprime_ordCompl hp hc0))).mul_right hdp
  refine rayBound_at_of_finiteArtin hd κ hg hK hD (dvd_mul_right N M)
    (dvd_mul_left M N) hb hs ht ?_
  intro ε hε
  obtain ⟨L,hfin,hab,π,_,hπ,hL,hq⟩ := exists_cm_character_field hd κ hK hD hg.continuous hε
  have : NumberField L := NumberField.of_module_finite K L
  refine ⟨L,inferInstance,inferInstance,inferInstance,hab,π,frobLabels K,
    fun s t e ↦ ((hq s t).mp e).le, labelled_frobeniusLifts hd κ hK hD B ι ψ π hπ,?_,?_⟩
  · have hQ := hs.2.1
    have hQ0 := absNorm_eq_zero_iff.not.mp (hs.2.2.2.2.1.trans_ne hp.ne_zero)
    have := hQ.isMaximal hQ0
    obtain ⟨W,hW,hWQ⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 L)))
    exact (not_dvd_conductor_iff_unramified hQ hQ0 W).mpr (hu ε hε L hL W hW hWQ)
  · intro ℓ hℓ hne
    rw [Nat.factorization_mul hD0 (Nat.ordCompl_pos p (NeZero.ne _)).ne', Finsupp.add_apply,
      Nat.factorization_ordCompl, Finsupp.erase_ne hne]
    exact Nat.add_le_add_left (norm_factorization_le_residual hd κ hg hK hD hlarge
      hε hR hL hℓ hne) _

/-- Construction and uniqueness of the primitive character with a match
away from finitely many primes. The bound here is by the residual field. -/
theorem existsUnique_match_of_opposite (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hlarge : N ^ 2 < p) (hc : p.Coprime (N * D)) {P Q : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (hu : UnramifiedOpposite hd κ ψ Q)
    {R : IntermediateField K ℚbar} [FiniteDimensional K R] [NumberField R]
    [IsAbelianGalois K R] (hR : CutsOut hd κ ψ 1 R) :
    ∃! x : PrimChar K σ, absNorm x.1 ∣ ordCompl[p] (absNorm (abelianConductor K R).finitePart) ∧
      MatchesAway g x.2.val := by
  obtain ⟨b,f,l,hb,hb',hle,hf,hr⟩ := rayBound_of_opposite hd κ hg hK hD hlarge hc hs ht hu hR
  obtain ⟨ξ,he⟩ := match_of_ray hd κ hg hK hD hb hb' hle hr
  have hf0 : f ≠ ⊥ := fun h => hb (bot_unique (h ▸ hle))
  obtain ⟨x,hx,hg'⟩ := he.primitive hf0
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D:ℤ)).natAbs
  refine ⟨x, ⟨(absNorm_dvd_absNorm_of_le hx).trans
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hD0) hf),hg'⟩, ?_⟩
  rintro y ⟨hy,hg''⟩
  have hy0 := absNorm_eq_zero_iff.not.mp
    (ne_zero_of_dvd_ne_zero (Nat.ordCompl_pos p (NeZero.ne _)).ne' hy)
  exact hg''.unique_character hK hD hy0 (fun h => hf0 (bot_unique (h ▸ hx))) hg'

#print axioms rayBound_of_opposite
#print axioms existsUnique_match_of_opposite

end Ribet
end
end Paper60.OggPort
