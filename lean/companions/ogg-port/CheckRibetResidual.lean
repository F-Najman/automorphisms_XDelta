import CheckRibetCriterion
import Paper60.CMBridgeWork.RayResidual

/-! # A single residual field for all conductor tests away from p

Choose the split Tate prime above N². Every bad-prime exponent can then
be read at the first reduction of the character. The opposite prime over
p is deliberately excluded from this argument. -/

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

private theorem restrict_eq_one_iff (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) {ε : ℝ} {M : IntermediateField K ℚbar}
    [IsAbelianGalois K M] (h : CutsOut hd κ ψ ε M) (s : ℚbar ≃ₐ[K] ℚbar) :
    AlgEquiv.restrictNormalHom M s = 1 ↔
      ‖(ψ ((cmGalEquiv hK hD hd κ).symm s) : k) - 1‖ < ε := by
  rw [← h]
  constructor
  · intro he z
    rw [cmGalEquiv_symm_apply, ← AlgEquiv.restrictNormalHom_apply M s z, he]
    rfl
  · intro he
    apply AlgEquiv.ext
    intro z
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact he z

/-- At every prime of K of norm less than p, the residual extension
bounds the local conductor exponents of all finite character fields. -/
theorem exponent_le_residual_field (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ))
    {M L : IntermediateField K ℚbar} [FiniteDimensional K M] [FiniteDimensional K L]
    [NumberField M] [NumberField L] [IsAbelianGalois K M] [IsAbelianGalois K L]
    {ε : ℝ} (hM : CutsOut hd κ ψ 1 M) (hL : CutsOut hd κ ψ ε L)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : absNorm v.asIdeal < p) :
    (abelianConductor K L).exponent v ≤ (abelianConductor K M).exponent v := by
  have : IsGalois K ℚbar := IsGalois.tower_top_of_isGalois ℚ K ℚbar
  let e := cmGalEquiv hK hD hd κ
  refine exponent_le_residual M L v (Fact.out (p := p.Prime)) hv ?_
    (ψ.comp e.symm.toMulEquiv.toMonoidHom) (restrict_eq_one_iff hd κ hK hD hM)
    (restrict_eq_one_iff hd κ hK hD hL)
  intro n hn
  rw [← map_natCast (algebraMap ℚ_[p] k), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr hn

/-- The residual field controls the norm of every conductor away from p. -/
theorem norm_factorization_le_residual (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p)
    {M L : IntermediateField K ℚbar} [FiniteDimensional K M] [FiniteDimensional K L]
    [NumberField M] [NumberField L] [IsAbelianGalois K M] [IsAbelianGalois K L]
    {ε : ℝ} (hε : 0 < ε) (hM : CutsOut hd κ ψ 1 M) (hL : CutsOut hd κ ψ ε L)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    (absNorm (abelianConductor K L).finitePart).factorization ℓ ≤
      (absNorm (abelianConductor K M).finitePart).factorization ℓ :=
  norm_factorization_le_of_exponents (A := abelianConductor K L)
    (B := abelianConductor K M) (NeZero.ne N) hK (Fact.out (p := p.Prime)) hpN
    (fun _ h ht e ↦ not_dvd_conductor_of_cmFrobenius hd κ hg L hε hL h ht e)
    (exponent_le_residual_field hd κ hK hD hM hL) hℓ hℓp

/-- A single field suffices. It is the field of the reduction modulo the
maximal ideal, defined by the strict inequality of radius one. -/
def ResidualBound (K : Type) [Field K] [NumberField K] [Algebra K ℚbar]
    (N : ℕ) (ψ : U →* kˣ) : Prop :=
  ∃ (M : IntermediateField K ℚbar) (_ : FiniteDimensional K M)
      (_ : NumberField M) (_ : IsAbelianGalois K M), CutsOut hd κ ψ 1 M ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N →
      D.factorization ℓ + (absNorm (abelianConductor K M).finitePart).factorization ℓ ≤
        N.factorization ℓ

/-- For a sufficiently large Tate prime the bad-prime conductor bounds
at all precisions are equivalent to the test on one residual field. -/
theorem badPrimeBound_iff_residual (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (hpN : N ^ 2 < p) :
    BadPrimeBound hd κ K N ψ ↔ ResidualBound hd κ K N ψ := by
  constructor
  · intro h
    obtain ⟨M,hfin,hab,_,_,_,hcut,_⟩ :=
      exists_cm_character_field hd κ hK hD hg.continuous (show (0 : ℝ) < 1 by norm_num)
    have : NumberField M := NumberField.of_module_finite K M
    exact ⟨M, hfin, inferInstance, hab, hcut, h 1 one_pos M hcut⟩
  · rintro ⟨M,_,_,_,hM,hbounds⟩ ε hε L _ _ _ hL ℓ hℓ hN
    have hℓp : ℓ ≠ p := by
      have h := Nat.le_of_dvd (NeZero.pos N) hN
      nlinarith
    have he := norm_factorization_le_residual hd κ hg hK hD hpN hε hM hL hℓ hℓp
    exact (Nat.add_le_add_left he _).trans (hbounds ℓ hℓ hN)

/-- It suffices to find one character unramified at the opposite prime
and verify the conductor bound at the primes of N for its residual field. -/
def ResidualInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
      (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
      (N : ℕ+) (g : Newform N 2), HasCMBy g D →
    ∃ (_ : Algebra K ℚbar) (_ : IsScalarTower ℚ K ℚbar)
      (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p)
      (ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ) (P Q : Ideal (𝓞 K)),
      (N : ℕ) ^ 2 < p ∧ p.Coprime (N * D) ∧ pairAt p P Q ∧ ControlsNorm (placeMap ι σ) p P ∧
      CMFrobenius hd κ g p ι.toRingHom ψ ∧
      UnramifiedOpposite hd κ ψ Q ∧ ResidualBound hd κ K N ψ

theorem ResidualInput.localInput (h : ResidualInput) : LocalInput := by
  intro K _ _ σ D hK hD hd _ κ N g hg
  obtain ⟨a,t,p,hp,ι,ψ,P,Q,hlarge,hc,hs,ht,hψ,hu,hb⟩ := h K σ D hK hD hd κ N g hg
  exact ⟨a,t,p,hp,ι,ψ,P,Q,hc,hs,ht,hψ,hu,(badPrimeBound_iff_residual hd κ hψ hK hD hlarge).mpr hb⟩

theorem ResidualInput.modulus (h : ResidualInput) : RibetModulus :=
  h.localInput.modulus

#print axioms exponent_le_residual_field
#print axioms norm_factorization_le_residual
#print axioms badPrimeBound_iff_residual
#print axioms ResidualInput.localInput
#print axioms ResidualInput.modulus

end Ribet
end
end Paper60.OggPort
