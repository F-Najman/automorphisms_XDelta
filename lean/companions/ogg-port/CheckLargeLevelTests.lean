import CheckAllLevelsCriterion
import CheckRibetComplete
import Paper60.SectionSeven.Brandt.Coverage
import TauCeti.NumberTheory.Padics.Cardinality

/-! # The trace certificates in §7 and modularity

Use the numerical tests for the actual subgroup. A certificate of strict
trace is only used when the gonality inequality fails. No comparison of
twists between distinct packets is needed.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke Paper60.GonalityBridge Paper60.Levels Paper60.SectionSeven
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Only one choice of witnesses for the primitive packets is needed.
There are no omitted good primes. -/
def HasClassicalTwistBound (d : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N →
    ∃ P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
        IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p)
          (k := PadicAlgCl p) Set.finite_empty a,
      Nat.card (ClassicalSelfTwistCopies P) ≤ d

/-- The outstanding comparison for the large-level argument is one-sided. -/
abbrev PacketCMUpperBound : Prop :=
  HasClassicalTwistBound Δ (Module.finrank ℂ (cmSubspaceDelta N Δ))

/-- The trace branch is needed only for a good prime at which gonality
does not suffice. The auxiliary prime is chosen larger than N and ℓ. -/
def StrictTraceIntersection (ι : ℚbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N),
    ¬ 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X) →
    StrictTraceDelta N ℓ → ∀ (p : ℕ) [Fact p.Prime], N + ℓ < p →
      FiniteHeckeIntersectionFormula N Δ p (PadicAlgCl p) ℓ hg ι

/-- No old copy can carry a classical self-twist at squarefree X₀. -/
theorem squarefreeTop_twistBound_zero (hN : Squarefree N) :
    HasClassicalTwistBound (N := N) ⊤ 0 := by
  intro p _ _
  obtain ⟨P⟩ := exists_primitivePackets (M := N) (H := ⊤) (p := p)
    (k := PadicAlgCl p) (Set.finite_empty : (∅ : Set ℕ).Finite)
  let : IsEmpty (ClassicalSelfTwistCopies P) := ⟨fun i =>
    top_classicalSelfTwist_level_not_squarefree P i (hN.squarefree_of_dvd (P i.val.1).level_dvd)⟩
  exact ⟨P, by simp⟩

/-- The two alternatives in §7 suffice with a bound on the number of
classical self-twists. This accepts the existing strict trace certificates
directly, without a new comparison of bases for each level. -/
theorem modular_of_numerical_alternative (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (ι : ℚbar →ₐ[ℚ] ℂ) {d : ℕ} (hcount : HasClassicalTwistBound Δ d)
    (hsmall : 2 * d + 1 < Analytic.genus Γ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    (halt : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X) ∨ StrictTraceDelta N ℓ)
    (hint : ¬ 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X) → StrictTraceIntersection Δ ι) :
    ∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + ℓ + 1)
  let : Fact p.Prime := ⟨hprime⟩
  have hpN : ¬ p ∣ N := fun h => (by omega : N < p).not_ge (Nat.le_of_dvd (NeZero.pos N) h)
  obtain ⟨P, hP⟩ := hcount p hpN
  have hcard : 2 * Nat.card (ClassicalSelfTwistCopies P) < Analytic.genus Γ - 1 := by omega
  by_cases hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X)
  · exact modular_of_gonality_allLevels P hpN ℓ hg hs ι hcard hgon
  have ht := halt.resolve_left hgon
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨_, _, _, _, _, b, _, _, _, _, h⟩ := exists_primitiveBasis_norm_trace N Δ
  have he := (h ℓ hg).1
  refine modular_of_norm_allLevels P hpN ℓ hg hs ι τ.toRingHom (by omega)
    hcard (hint hgon ℓ hg hgon ht p (by omega)) b _ he ?_
  have htrace := (ht ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg) Δ).1
  have heq := congrArg Complex.re (sumSqOp_trace_eq_sum_norm_sq N Δ ℓ hg b _ he)
  rw [Complex.ofReal_re] at heq
  rw [← heq]
  exact htrace

#print axioms squarefreeTop_twistBound_zero
#print axioms modular_of_numerical_alternative

end
end Paper60.OggPort
