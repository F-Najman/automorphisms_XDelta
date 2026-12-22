import CheckFourierTateRealization

/-! # Common interface for the applications of Lemma 8.2 (Paper 60)

`PowerSeparates N Δ d` says that one Galois element `σ` separates the diamond `⟨d⟩`
on the rational 2-adic Tate module of `J_Δ(N)`: every `ℚ₂`-linear endomorphism `u`
commuting with some positive power of the Frobenius operator `frob N Δ 2 σ` also
commutes with the diamond operator `op N Δ 2 (.dia d)`.

The operators are the ones of `Paper60.OggPort.TateRealization`
(`companions/ogg-port/CheckFourierTateRealization.lean`):

* `frob N Δ 2 σ = (JH.tateGaloisRep N Δ 2 σ).baseChange ℚ_[2]`,
* `op N Δ 2 j = (tateGenOpH N Δ ∅ 2 j).baseChange ℚ_[2]`.

Worker 1 (geometric bridge) consumes this definition; Worker 2 (level 69 and
further levels) produces instances of it. Do not change the statement without the
coordinator. -/

set_option autoImplicit false

namespace Paper60.Lemma82

open ModularCurve Paper60.OggPort Paper60.OggPort.TateRealization
open scoped TensorProduct

local notation "Qb" => AlgebraicClosure ℚ

/-- A single Galois element `σ` such that every `ℚ₂`-linear endomorphism of
`ℚ₂ ⊗ T₂(J_Δ(N))` commuting with a positive power of `Frob(σ)` commutes with the
diamond operator `⟨d⟩`. -/
def PowerSeparates (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (d : (ZMod N)ˣ) : Prop :=
  ∃ σ : Qb ≃ₐ[ℚ] Qb,
    ∀ (u : Module.End ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ))) (n : ℕ), 0 < n →
      Commute (frob N Δ 2 σ ^ n) u → Commute (op N Δ 2 (CohCarrier.Gen.dia d)) u

end Paper60.Lemma82
