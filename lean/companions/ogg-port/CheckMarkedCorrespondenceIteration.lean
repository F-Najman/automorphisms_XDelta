import CheckMarkedHeckeCriterion

/-! Iteration and cusp preservation from the twisted Hecke identities on the compact curve. -/

set_option autoImplicit false

namespace Paper60.OggPort

open Function Paper60.GonalityBridge Paper60.Hecke Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry

noncomputable section

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "ΓΔ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve ΓΔ
local notation "T" => divisorOperator N ℓ Δ hg
local notation "Cusps" => Set.range (ofCusp (Γ := Analytic.projectiveGroup ΓΔ))

omit [NeZero N] in
/-- Successively choose a target automorphism in the one-step correspondence identity.
This gives identities on every iterated Hecke divisor. -/
theorem analyticAut_iteratedHeckePointDivisor_of_twisted_identity
    (hstep : ∀ u : Analytic.Aut ΓΔ, ∃ w : Analytic.Aut ΓΔ, ∀ P : XΔ,
      pointDivisor N ℓ Δ hg (u P) = WeilDivisor.pushforward w (pointDivisor N ℓ Δ hg P))
    (u : Analytic.Aut ΓΔ) :
    ∃ v : ℕ → Analytic.Aut ΓΔ, v 0 = u ∧ ∀ (n : ℕ) (P : XΔ),
      (T^[n]) (WeilDivisor.ofPoint (u P)) =
        WeilDivisor.pushforward (v n) ((T^[n]) (WeilDivisor.ofPoint P)) := by
  classical
  choose next hnext using hstep
  have hdiv (a : Analytic.Aut ΓΔ) (D : WeilDivisor XΔ) :
      T (WeilDivisor.pushforward a D) = WeilDivisor.pushforward (next a) (T D) := by
    induction D using WeilDivisor.induction_add_ofPoint with
    | zero => simp
    | add_ofPoint D P =>
      simp only [map_add, WeilDivisor.pushforward_ofPoint, divisorOperator_ofPoint, hnext,
        add_right_cancel_iff]
  refine ⟨fun n => (next^[n]) u, rfl, ?_⟩
  intro n P
  induction n with
  | zero => exact (WeilDivisor.pushforward_ofPoint u P).symm
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, hdiv]

/-- Every analytic automorphism preserves the cusps in both directions. The iterated
divisors at a cusp have uniformly bounded support, whereas the support sizes at an
interior point are unbounded. -/
theorem analyticAut_mem_cusps_iff_of_twisted_identity
    (hstep : ∀ u : Analytic.Aut ΓΔ, ∃ w : Analytic.Aut ΓΔ, ∀ P : XΔ,
      pointDivisor N ℓ Δ hg (u P) = WeilDivisor.pushforward w (pointDivisor N ℓ Δ hg P))
    (u : Analytic.Aut ΓΔ) (P : XΔ) : u P ∈ Cusps ↔ P ∈ Cusps := by
  obtain ⟨v, _, h⟩ := analyticAut_iteratedHeckePointDivisor_of_twisted_identity N Δ ℓ hg hstep u
  simpa only [Set.mem_range, eq_comm] using
    MarkedHecke.preserves_cusps_of_iterateIdentity N ℓ Δ hg u v h P

/-- The end of Section 5 requires only a successor automorphism at each
step. The successor need not be explicitly identified as a Galois conjugate. -/
theorem analyticAut_modular_of_twisted_identity (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hstep : ∀ u : Analytic.Aut ΓΔ, ∃ w : Analytic.Aut ΓΔ, ∀ P : XΔ,
      pointDivisor N ℓ Δ hg (u P) = WeilDivisor.pushforward w (pointDivisor N ℓ Δ hg P))
    (u : Analytic.Aut ΓΔ) : Analytic.IsModular u := by
  obtain ⟨v, _, h⟩ := analyticAut_iteratedHeckePointDivisor_of_twisted_identity N Δ ℓ hg hstep u
  exact MarkedHecke.modular_of_iterateIdentity N ℓ Δ hg hs u v h

#print axioms analyticAut_modular_of_twisted_identity
#print axioms analyticAut_iteratedHeckePointDivisor_of_twisted_identity
#print axioms analyticAut_mem_cusps_iff_of_twisted_identity

end
end Paper60.OggPort
