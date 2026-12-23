import CheckPacketCMCount

/-! # The real self-twist problem for weight two

Use the plus map on periods. Symmetrizing the translates permits a
Galois conjugation of the roots of unity on that single summand.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.RealTwist

open CongruenceSubgroup ModularFormClass HeckeRing.GL2 ModularCurve TauCeti
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N : ℕ} [NeZero N]

def reflect (γ : Gamma1 N) : Gamma1 N :=
  ⟨Period.jConjSL γ.val, by
    exact (GammaH_bot N).le (CohCarrier.jConjSL_mem_GammaH N ⊥ ((GammaH_bot N).ge γ.property))⟩

def plus (f : CuspForm (Gamma1 N) 2) (γ : Gamma1 N) : ℂ :=
  periodMapOf (Gamma1 N) f (Additive.ofMul γ) +
    periodMapOf (Gamma1 N) f (Additive.ofMul (reflect γ))

def InertKernel (d : ℤ) (B : Finset ℕ) (f : CuspForm (Gamma1 N) 2) : Prop :=
  ∀ (q : ℕ) (hq : q.Prime), q.Coprime N → q ∉ B → kroneckerSym d (q : ℤ) = -1 →
    heckeTCuspNat 2 q (_hn := ⟨hq.ne_zero⟩) f = 0

#print axioms reflect
#print axioms plus
#print axioms InertKernel

end

end Paper60.OggPort.RealTwist
