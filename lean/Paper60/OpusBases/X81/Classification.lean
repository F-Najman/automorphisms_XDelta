import Paper60.OpusBases.X81.Action
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(81)

X₀(81) is the cyclic trigonal curve `y³ = t⁶ + 9t³ + 27` (`X81.Model`). Every automorphism acts
on `t` by a Möbius map permuting the six roots of `t⁶ + 9t³ + 27` (`exists_mobius`). The roots
reduce to six distinct roots modulo `19`, and only six Möbius maps over `𝔽₁₉` permute those (`stab`).
At most three automorphisms fix `ℂ(t)` (`card_fixing_le`), so there are at most `3 · 6 = 18`
automorphisms (`card_le_of_mobius`). The eighteen modular automorphisms realize the bound. -/

namespace Paper60.OpusBases.X81
open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The upper bound on the function-field automorphism group of X₀(81). -/
theorem field_bound : Nat.card (L81 ≃ₐ[ℂ] L81) ≤ 18 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split sexZ 19 sexZ_monic 5 8 12
    [16, 17, 18] roots_nodup (by rw [sexZ_natDegree]; rfl) sexZ_roots
  rw [stab] at himg
  calc Nat.card (L81 ≃ₐ[ℂ] L81)
      ≤ 3 * (OpusFour.Mobius.images R).ncard :=
        card_le_of_mobius t transcendental_t R hRnd h3 (fun σ ↦ exists_mobius σ R hR)
          (card_fixing_le transcendental_t model_y adjoin_eq_top)
    _ ≤ 3 * 6 := Nat.mul_le_mul_left 3 himg

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(81)| = 18** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 18 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular81]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  rw [X0Batch.modular81, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 81.** X₀(81) has genus four and exactly eighteen analytic
automorphisms, all modular. -/
theorem full81 : X0Batch.Full 81 4 18 :=
  ⟨X0Batch.genus81, card_aut, all_modular⟩

end
end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.full81
