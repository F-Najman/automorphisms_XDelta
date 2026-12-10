import NormalizerDelta.IndexComputation
import Paper60.NormalizerOrder
import Paper60.Level63ExactOrder

/-! # Modular and non-modular automorphisms of X₀(63)

The normalizer of Γ₀(63) in PSL₂(ℝ) has index 24 over Γ₀(63), so X₀(63) has exactly 24 modular
automorphisms (§10 of the paper: of the 48 automorphisms of X₀(63), 24 are modular). If the diamond of X_{Δ63}(63) is central, then the
96 automorphisms of X_{Δ63}(63) descend to 48 distinct automorphisms of X₀(63), so X₀(63) has a
non-modular automorphism (Elkies). -/

namespace Paper60

open NormalizerLean.IndexComputation

/-- For `Δ = ⊤` the group `Γ_Δ(N)` is `Γ₀(N)`. -/
theorem gammaDelta_top (N : ℕ) : gammaDelta N ⊤ = CongruenceSubgroup.Gamma0 N := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem mem_unitResidues_residue {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    residue u ∈ unitResidues N :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩

/-- The normalizer index of `Γ₀(63)`: here `h* = 3`, `n* = 7`, and
`1 · (ψ(63)/ψ(7)) · 2 = 24`. -/
private theorem card_BG_gamma0_63 :
    Nat.card (NormalizerLean.BG (NormalizerLean.GammaDeltaR 63 (⊤ : Subgroup (ZMod 63)ˣ))) = 24 :=
  (indices_of_checks (⊤ : Subgroup (ZMod 63)ˣ) (unitResidues 63) 3 1 24
    (fun u => iff_of_true (Subgroup.mem_top u) (mem_unitResidues_residue u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2

/-- The modular automorphisms of X₀(63): the normalizer of Γ₀(63) has index 24 over Γ₀(63) in PSL₂(ℝ). -/
theorem gamma0_63_modularAut_count :
    Nat.card {u : Analytic.Aut (gammaDelta 63 ⊤) // Analytic.IsModular u} = 24 := by
  rw [Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ (Subgroup.mem_top _),
    gammaDeltaReal_eq_normalizerLean]
  exact card_BG_gamma0_63

namespace Level63

/-- If the diamond is central, the automorphisms of X_{Δ63}(63) descend to 48 distinct automorphisms of X₀(63). -/
theorem card_descentHom_range_of_central (h : ∀ u : CoverAut, Commute u deck) :
    Nat.card descentHom.range = 48 := by
  have ht : descending = ⊤ := (Subgroup.eq_top_iff' _).mpr fun u =>
    Subgroup.mem_centralizer_singleton_iff.mpr (h u)
  have he : Nat.card CoverAut = Nat.card descending := by rw [ht, Subgroup.card_top]
  have h2 := card_descending
  rw [← he, card_coverAut_eq_96] at h2
  omega

end Level63

/-- Elkies: X₀(63) has a non-modular automorphism (assuming the diamond on X_{Δ63}(63) is central). -/
theorem exists_nonmodular_gamma0_63_of_central (h : ∀ u : Level63.CoverAut, Commute u Level63.deck) :
    ∃ u : Analytic.Aut (gammaDelta 63 ⊤), ¬ Analytic.IsModular u := by
  have hcount := gamma0_63_modularAut_count
  rw [gammaDelta_top] at hcount ⊢
  by_contra hall
  simp only [not_exists, not_not] at hall
  have : Finite {u : Level63.BaseAut // Analytic.IsModular u} :=
    Nat.finite_of_card_ne_zero (by rw [hcount]; decide)
  let f : Level63.descentHom.range → {u : Level63.BaseAut // Analytic.IsModular u} :=
    fun a => ⟨a.val, hall a.val⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun x => x.val) hab :)
  have hle := Nat.card_le_card_of_injective f hf
  rw [Level63.card_descentHom_range_of_central h, hcount] at hle
  omega

end Paper60
