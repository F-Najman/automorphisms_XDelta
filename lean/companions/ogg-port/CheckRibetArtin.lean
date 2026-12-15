import CheckRibetSplitRay
import Paper60.CMBridgeWork.RayConductor

/-! # A finite Artin criterion for Ribet reciprocity

Only finite extensions and their arithmetic Frobenius elements enter
the criterion. The two local requirements are stated on Tau Ceti's
abelian conductor. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 NumberField Ideal CMThetaForms TauCeti TauCeti.Multiquadratic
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

include hd in
/-- The choice of an auxiliary split prime outside the level is unconditional.
It can also be taken above any prescribed lower bound. -/
theorem exists_split_auxiliary_prime (N : ℕ) [NeZero N] (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p.Coprime (N * D) ∧ kroneckerSym (-(D : ℤ)) p = 1 := by
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D : ℤ)).natAbs
  obtain ⟨p, hp, hb, hm⟩ := Nat.exists_prime_gt_modEq_one B (mul_ne_zero (NeZero.ne N) hD0)
  refine ⟨p, hp, hb, hm.gcd_eq.trans (Nat.coprime_one_left _), ?_⟩
  have e : (p : ZMod (-(D : ℤ)).natAbs) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 (-(D : ℤ)).natAbs).mpr
      (by simpa using hm.of_dvd (dvd_mul_left D N))
  have h := fundamentalDiscriminantChar_intCast hd (p : ℤ)
  rw [Int.cast_natCast, e, map_one] at h
  exact h.symm

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2} {σ : K →+* ℂ}

/-- The arithmetic bound M need not contain the newform level N.
Any common multiple B prime to p can be used to exclude primes. -/
theorem rayBound_at_of_finiteArtin (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {M B : ℕ} [NeZero B] (hNB : N ∣ B) (hMB : M ∣ B)
    (hpN : p.Coprime (B * D)) {P Q : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (h : ∀ ε : ℝ, 0 < ε →
      FiniteArtinAt D M p (span {((B * D * p : ℕ) : 𝓞 K)}) Q ψ ι (weight hd κ ι ψ) ε) :
    RayBound σ hd κ M ι ψ := by
  have hD0 : D ≠ 0 := by simpa using NeZero.ne (-(D : ℤ)).natAbs
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  have hp := Fact.out (p := p.Prime)
  obtain ⟨hP,hQ,hne,eP,eQ,he⟩ := hs
  have hb : span {((B * D * p : ℕ) : 𝓞 K)} ≤ P := by
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, he]
    exact Ideal.mul_le_right.trans Ideal.mul_le_left
  have hb' : span {((B * D * p : ℕ) : 𝓞 K)} ≤ span {(M : 𝓞 K)} :=
    Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast
      (hMB.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  obtain ⟨f,hf,hprec⟩ := exists_finiteRayPrecision_of_artin hp
    (Nat.coprime_mul_iff_right.mp hpN).2 hD0 (ne_zero_of_dvd_ne_zero (NeZero.ne B) hMB)
    hP (absNorm_eq_zero_iff.not.mp (eP.trans_ne hp.ne_zero))
    hQ (absNorm_eq_zero_iff.not.mp (eQ.trans_ne hp.ne_zero)) he hb hb' h
  exact rayBound_at_of_finiteRayPrecision hd κ hg hK hD hNB hMB hpN ⟨hP,hQ,hne,eP,eQ,he⟩ ht hf hprec

/-- For a CM Frobenius packet, sufficiently fine finite extensions with
the local bounds imply the full principal-ideal identity and level bound. -/
theorem rayBound_of_finiteArtin (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (hpN : p.Coprime (N * D)) {P Q : Ideal (𝓞 K)}
    (hs : pairAt p P Q) (ht : ControlsNorm (placeMap ι σ) p P)
    (h : ∀ ε : ℝ, 0 < ε →
      FiniteArtinAt D N p (span {((N * D * p : ℕ) : 𝓞 K)}) Q ψ ι (weight hd κ ι ψ) ε) :
    RayBound σ hd κ N ι ψ :=
  rayBound_at_of_finiteArtin hd κ hg hK hD dvd_rfl dvd_rfl hpN hs ht h

/-- Finite-extension input for Proposition 6.1. The split prime is required
to work at all precisions, while the extensions may vary freely. -/
def FiniteArtin : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
      (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
      (N : ℕ+) (g : Newform N 2), HasCMBy g D →
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p) (P Q : Ideal (𝓞 K)),
      p.Coprime (N * D) ∧ pairAt p P Q ∧ ControlsNorm (placeMap ι σ) p P ∧
      ∀ ψ, CMFrobenius hd κ g p ι.toRingHom ψ → ∀ ε : ℝ, 0 < ε →
        FiniteArtinAt D N p (span {(((N : ℕ) * D * p : ℕ) : 𝓞 K)}) Q ψ ι (weight hd κ ι ψ) ε

theorem FiniteArtin.reciprocity (h : FiniteArtin) : Reciprocity := by
  intro K _ _ σ D hK hD hd _ κ N g hg
  obtain ⟨p, hp, ι, P, Q, hc, hs, ht, hfin⟩ := h K σ D hK hD hd κ N g hg
  exact ⟨p, hp, ι, fun ψ hψ ↦ rayBound_of_finiteArtin hd κ hψ hK hD hc hs ht (hfin ψ hψ)⟩

theorem FiniteArtin.modulus (h : FiniteArtin) : RibetModulus :=
  h.reciprocity.modulus

#print axioms exists_split_auxiliary_prime
#print axioms rayBound_at_of_finiteArtin
#print axioms rayBound_of_finiteArtin
#print axioms FiniteArtin.reciprocity
#print axioms FiniteArtin.modulus

end Ribet
end
end Paper60.OggPort
