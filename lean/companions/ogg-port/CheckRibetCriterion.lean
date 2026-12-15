import CheckRibetLocal

/-! # The two local inputs for the CM upper bound

One CM character at one split prime suffices for each form. The local
input concerns only ramification at the opposite prime and conductor
exponents at primes of the level. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 NumberField Ideal CMThetaForms TauCeti
open scoped NumberField Classical ModularForm

noncomputable section

namespace Ribet

local notation "ℚbar" => AlgebraicClosure ℚ

/-- All the choices of the local criterion can be made unconditionally
at arbitrarily large split primes. The extra conditions on these choices
in LocalInput below are not proved here. -/
theorem exists_split_packet {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {D : ℕ} (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (hd : Int.IsFundamentalDiscr (-(D : ℤ)))
    [NeZero (-(D : ℤ)).natAbs] (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {N : ℕ} [NeZero N] {g : Newform N 2} (hg : HasCMBy g D) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p)
      (ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ) (P Q : Ideal (𝓞 K)),
      B < p ∧ p.Coprime (N * D) ∧ pairAt p P Q ∧ ControlsNorm (placeMap ι σ) p P ∧
        CMFrobenius hd κ g p ι.toRingHom ψ := by
  obtain ⟨p,hp,hB,hc,hs⟩ := exists_split_auxiliary_prime hd N B
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι,ψ,hψ⟩ := exists_cmFrobenius_equiv hd κ g p hg
  obtain ⟨P,Q,hpair,ht⟩ := exists_controlled_pair ι σ hK hD hs
  exact ⟨p, inferInstance, ι, ψ, P, Q, hB, hc, hpair, ht, hψ⟩

/-- Remaining local comparison. Both conditions use the same embedding
of K, the same character and the same split Tate prime. No assertion
about Hecke characters or ray relations is part of the hypothesis. -/
def LocalInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
      (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
      (N : ℕ+) (g : Newform N 2), HasCMBy g D →
    ∃ (_ : Algebra K ℚbar) (_ : IsScalarTower ℚ K ℚbar)
      (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p)
      (ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ) (P Q : Ideal (𝓞 K)),
      p.Coprime (N * D) ∧ pairAt p P Q ∧ ControlsNorm (placeMap ι σ) p P ∧
      CMFrobenius hd κ g p ι.toRingHom ψ ∧
      UnramifiedOpposite hd κ ψ Q ∧ BadPrimeBound hd κ K N ψ

/-- The good-prime converse follows from one character satisfying the
two local conditions. No theta transformation law is needed. -/
theorem LocalInput.modulus (h : LocalInput) : RibetModulus := by
  intro K _ _ σ D hK hD N g hg
  have hd : Int.IsFundamentalDiscr (-(D : ℤ)) :=
    hD ▸ Multiquadratic.isFundamentalDiscr_discr hK
  have : NeZero (-(D : ℤ)).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (hD ▸ discr_ne_zero K)⟩
  let κ := IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (-(D : ℤ)).natAbs ℚ) (M := ℚbar)
  obtain ⟨_,_,p,hp,ι,ψ,P,Q,hc,hs,ht,hψ,hu,hb⟩ := h K σ D hK hD hd κ N g hg
  obtain ⟨b,f,l,hb0,hbt,hbf,hf,hr⟩ := rayBound_of_local hd κ hψ hg hK hD hc hs ht hu hb
  obtain ⟨ξ,he⟩ := match_of_ray hd κ hψ hK hD hb0 hbt hbf hr
  exact ⟨f, ξ, hf, he⟩

#print axioms exists_split_packet
#print axioms LocalInput.modulus

end Ribet
end
end Paper60.OggPort
