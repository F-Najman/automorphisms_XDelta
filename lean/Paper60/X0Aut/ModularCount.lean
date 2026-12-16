import NormalizerDelta.IndexComputation
import Paper60.NormalizerOrder

namespace Paper60
open NormalizerLean NormalizerLean.IndexComputation

/-- For `Δ = ⊤` the group `Γ_Δ(N)` is `Γ₀(N)`. -/
theorem gammaDelta_top (N : ℕ) : gammaDelta N ⊤ = CongruenceSubgroup.Gamma0 N := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

namespace X0Aut

/-- The modular count of `X₀(N)` from the normalizer formula, for `Δ = ⊤`. -/
theorem card_modular_top (N : ℕ) [NeZero N] (hN : 1 < N) (h index : ℕ)
    (hmax : Nat.findGreatest (admissible N (unitResidues N)) N = h)
    (hstable : ∀ Q ∈ exactDivisors (N / h ^ 2), fixesOrInverts (N / h) (unitResidues N) Q)
    (hformula : (1 : ℚ) * (psi N / psi (N / h ^ 2)) * (exactDivisors (N / h ^ 2)).card = index) :
    Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = index := by
  have coverage : ∀ u : (ZMod N)ˣ, u ∈ (⊤ : Subgroup (ZMod N)ˣ) ↔ residue u ∈ unitResidues N := by
    intro u
    simp only [Subgroup.mem_top, true_iff, residue, unitResidues, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  have hpos : 0 < (unitResidues N).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, by simp [unitResidues, hN]⟩
  have hi : (unitResidues N).card / ((unitResidues N).filter (· ∈ unitResidues N)).card = 1 := by
    rw [Finset.filter_true_of_mem (fun _ h ↦ h), Nat.div_self hpos]
  have hc := (indices_of_checks (⊤ : Subgroup (ZMod N)ˣ) (unitResidues N) h 1 index coverage hmax
    hi hstable hformula).2.2
  rw [Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ (Subgroup.mem_top _),
    gammaDeltaReal_eq_normalizerLean]
  exact hc

end X0Aut
end Paper60
