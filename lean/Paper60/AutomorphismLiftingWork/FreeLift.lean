import Paper60.AutomorphismLiftingWork.CoveringLift
import Paper60.CompactCurve
import Paper60.Congruence

/-! # The last lifting argument of §5, torsion-free case

Proof of `lem:orbifold` (Lemma 5.1 of `main.tex`, the last step of `thm:criterion`): an automorphism
`u` of `X_Δ(N)` which maps cusps to cusps (and, being bijective, non-cusps to non-cusps) induces an
automorphism of `Y_Δ(N) = Γ̄_Δ(N) \ ℍ`; since `ℍ` is simply connected, `u` lifts to an automorphism
`γ` of `ℍ` normalizing `Γ̄_Δ(N)`, so `u` is modular.

Here the case without elliptic points is proved: when every stabilizer of `Γ̄_Δ(N)` in `ℍ` is
trivial, `ℍ → Y_Δ(N)` is an ordinary covering.  The steps are in
`Paper60.FreeLiftWork` (covering map, lifting both `u` and `u⁻¹`, deck transformations,
holomorphy of the lifts, normalizer) and `Paper60.HalfPlaneAut` (holomorphic automorphisms of `ℍ`
are given by `PSL(2, ℝ)`); the conclusion is translated into `Analytic.IsModular` through
`Analytic.modular_iff_on_upperHalfPlane`.

The hypotheses `[NeZero N]` and `-1 ∈ Δ` are part of the fixed statement but are not used: the
argument works for every subgroup `H ≤ SL(2, ℤ)` whose image in `PSL(2, ℝ)` acts freely. -/

namespace Paper60

open MulAction
open scoped MatrixGroups UpperHalfPlane

theorem modular_of_preserves_cusps_of_free :
    ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), (-1 : (ZMod N)ˣ) ∈ Δ →
      ∀ u : Analytic.Aut (gammaDelta N Δ),
      (∀ z : ℍ, Nat.card (MulAction.stabilizer
        (Analytic.projectiveGroup (gammaDelta N Δ)) z) = 1) →
      (∀ P : Analytic.Curve (gammaDelta N Δ), (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) →
      Analytic.IsModular u := by
  intro N _ Δ _ u hfree hcusp
  have hfree' : ∀ z : ℍ,
      stabilizer (Analytic.projectiveGroup (gammaDelta N Δ)) z = ⊥ := fun z ↦
    Subgroup.card_eq_one.mp (hfree z)
  obtain ⟨g, hg⟩ := FreeLiftWork.exists_normalizer_of_preserves_cusps hfree' u hcusp
  exact (Analytic.modular_iff_on_upperHalfPlane u).mpr ⟨g, hg⟩

end Paper60

#print axioms Paper60.modular_of_preserves_cusps_of_free
#print axioms Paper60.FreeLiftWork.exists_normalizer_of_preserves_cusps
#print axioms Paper60.HalfPlaneAut.exists_eq_smul_of_leftInverse
