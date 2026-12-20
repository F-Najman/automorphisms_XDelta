import Check84Count
import Check84Reduction
import Paper60.X0Batch.Section8a

/-! # Paper 60, §8(a), X₀(84)

At 107 the Frobenius trace is 96, so there are exactly twelve rational
places. The resulting divisibility bound determines the full automorphism
order. We give both the compact analytic and geometric Fourier statements. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Paper60.X84
open ModularCurve AlgebraicCurve IsLocalRing Paper60.Specialization
local instance : Fact (Nat.Prime 107) := ⟨by decide⟩
local notation "Qb" => AlgebraicClosure ℚ
local notation "Δ" => (⊤ : Subgroup (ZMod 84)ˣ)
local notation "Γ" => CohCarrier.GammaH 84 Δ

theorem rational_places (A : ValuationSubring Qb) (hA : A.LiesOverPrime 107)
    [CharP (ResidueField A) 107] [IsAlgClosed (ResidueField A)]
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 107) :
    Nat.card {v : Place (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) //
      qExpArithFrobC 107 (ResidueField A) Γ • v = v} = 12 := by
  have hh := (frob_trace A hA σ hσ X84Hecke.trace_T).symm.trans
    (frobenius_point_count 84 Δ (by decide : ¬ 107 ∣ 84) A hA 2 (by decide) σ hσ)
  apply Nat.cast_injective (R := ℚ_[2])
  push_cast at hh ⊢
  linear_combination hh

/-- All 24 automorphisms of the compact analytic X₀(84) are modular. -/
theorem full84 : X0Batch.Full 84 11 24 := by
  apply X0Batch.full_of_card_eq X0Batch.genus84 (by decide) X0Batch.modular84
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨107, by decide⟩
  change A.LiesOverPrime 107 at hA
  have : CharP (ResidueField A) 107 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  exact order_of_count A hA σ hσ (rational_places A hA σ hσ)

end Paper60.X84

namespace Paper60.X0Aut
open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

/-- The same classification on the geometric Fourier function field. -/
theorem X0_84_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 84 ⊤
    genusFF Qb K = 11 ∧ Nat.card (K ≃ₐ[Qb] K) = 24 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 84 ⊤ ι a :=
  ⟨(Specialization.genusFF_eq_analyticGenus 84 ⊤).trans X84.full84.1,
    (card_fourierAut_eq_analytic 84 ⊤ X84.genus_ge).trans X84.full84.2.1,
    (fourier_all_modular_iff 84 ⊤ ι X84.genus_ge).mpr X84.full84.2.2⟩

end Paper60.X0Aut

#print axioms Paper60.X84.rational_places
#print axioms Paper60.X84.full84
#print axioms Paper60.X0Aut.X0_84_fourier_full_aut

namespace Paper60.X0Batch
open ModularCurve

/-- The order in the exact format of §8(a), at zero-based index 30. -/
theorem section8a_full_order_84 :
    let r := section8a.get (30 : Fin 37)
    letI : NeZero r.N := ⟨r.pos.ne'⟩
    let K := xHFunctionFieldBar r.N ⊤
    Nat.card (K ≃ₐ[AlgebraicClosure ℚ] K) =
      if r.N ∈ ({37, 63, 108} : Finset ℕ) then 2 * r.modular else r.modular := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact (X0Aut.X0_84_fourier_full_aut ι).2.1

end Paper60.X0Batch

#print axioms Paper60.X0Batch.section8a_full_order_84
