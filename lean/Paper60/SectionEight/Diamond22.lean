import Paper60.SectionEight.Diamond120
import Paper60.SectionEight.DiamondFixed
import Paper60.SectionEight.DiamondOrbit
import Paper60.SectionEight.DiamondModular

/-! # Every automorphism of the compact analytic X₁(22) descends to X₀(22)

The modular subgroup normalizes the order-five deck group. The orbit
bound makes the Sylow count less than five except in the order-120
case, where a cyclic stabilizer of order twelve forces normality.
-/

namespace Paper60.SectionEight.Diamond22

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Subgroup Paper60.Analytic ClaudeWork.DescentModular DiamondFixed
open NormalizerLean (pmOne)

noncomputable section

private theorem normal_of_bound {A : Type*} [Group A] [Finite A] (K M : Subgroup A)
    (hk : Nat.card K = 5) (hm : Nat.card M = 20) (hle : M ≤ normalizer (K : Set A))
    (hz : ∃ z : A, z ∈ center A ∧ orderOf z = 2)
    (hb : Nat.card A ≤ 80 ∨ (Nat.card A = 120 ∧ ∃ a : A, orderOf a = 12)) :
    K.Normal := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hi := M.card_mul_index
  rw [hm] at hi
  have hj := K.card_mul_index
  rw [hk] at hj
  have hpos := Nat.card_pos (α := A)
  have hn : ¬ 5 ∣ K.index := by omega
  have hp : IsPGroup 5 K := IsPGroup.of_card (n := 1) (by rw [hk, pow_one])
  let P := hp.toSylow hn
  rcases hb with hb | ⟨h120, he⟩
  · have hsmall : Nat.card (Sylow 5 A) ≤ M.index := by
      rw [P.card_eq_index_normalizer]
      exact index_antitone hle
    have hm' : Nat.card (Sylow 5 A) % 5 = 1 := card_sylow_modEq_one 5 A
    have : Subsingleton (Sylow 5 A) :=
      (Nat.card_eq_one_iff_unique.mp (by omega : Nat.card (Sylow 5 A) = 1)).1
    exact P.normal_of_subsingleton
  · exact Diamond120.normal h120 P hz he

abbrev h := (le_top : pmOne 22 ≤ ⊤)
abbrev K := DiamondDeck.group h
abbrev Base := Aut (gammaDelta 22 ⊤)

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)

theorem finite_aut : Finite G := Finite.of_injective _ (PlaceStab.autField (X := X)).injective
attribute [local instance] finite_aut

theorem card_deck : Nat.card K = 5 :=
  (DiamondDeck.card_group h DiamondCovers.cover_22.2).trans DiamondCovers.cover_22.1

theorem card_modular : Nat.card {u : G // IsModular u} = 20 := by
  rw [ClaudeWork.CorollaryX1.card_modularAut_X1 22 (by decide) (by decide)]
  decide +kernel

theorem twenty_dvd : 20 ∣ Nat.card G := by
  obtain ⟨M, hM⟩ := DiamondInvolution.modular_group
  rw [← card_modular, ← Nat.card_congr (Equiv.subtypeEquivRight hM)]
  exact M.card_subgroup_dvd_card

/-- There are no additional conjugates of the group of diamonds. -/
theorem normal : K.Normal := by
  obtain ⟨w, _, hw, hc, hfix, _⟩ := central_22
  obtain ⟨M, hM⟩ := DiamondInvolution.modular_group
  exact normal_of_bound K M card_deck ((Nat.card_congr
    (Equiv.subtypeEquivRight hM)).trans card_modular)
    (fun u hu => DiamondModular.modular_mem_norm (by decide) (by decide) u ((hM u).mp hu))
    ⟨w, hc, hw⟩ (DiamondOrbit.bound genus_field w hw hc hfix twenty_dvd)

theorem norm_eq_top : DiamondDeck.norm h = ⊤ := by
  have := normal
  exact normalizer_eq_top K

/-- Descent on the full automorphism group. -/
def descent : G →* Base :=
  (DiamondDeck.descent h DiamondCovers.cover_22.2).comp
    ((MonoidHom.id G).codRestrict (DiamondDeck.norm h) (fun _ => by rw [norm_eq_top]; trivial))

theorem descent_apply (u : G) (x : X) :
    forget h (u x) = descent u (forget h x) :=
  DiamondDeck.descent_apply h DiamondCovers.cover_22.2 ⟨u, by rw [norm_eq_top]; trivial⟩ x

theorem descent_ker : descent.ker = K := by
  ext u
  rw [MonoidHom.mem_ker]
  change DiamondDeck.descent h DiamondCovers.cover_22.2 ⟨u, _⟩ = 1 ↔ _
  rw [← MonoidHom.mem_ker, DiamondDeck.descent_ker]
  rfl

theorem card_aut : Nat.card G = 5 * Nat.card descent.range := by
  rw [← card_ker_mul_card_range descent, descent_ker, card_deck]

theorem modular_iff (u : G) : IsModular u ↔ IsModular (descent u) :=
  isModular_iff_of_descends (mem_zpowers _) h u (descent u) (descent_apply u)

theorem modular_mem_range (v : Base) (hv : IsModular v) : v ∈ descent.range := by
  obtain ⟨u, _, hu⟩ := DiamondModular.lift (by decide) (by decide) v hv
  refine ⟨u, Diffeomorph.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := forget_surjective h y
  exact (descent_apply u x).symm.trans (hu x)

theorem classification_iff :
    (Nat.card G = 20 ∧ ∀ u : G, IsModular u) ↔ Nat.card descent.range = 4 := by
  constructor
  · intro ⟨hc, _⟩
    rw [card_aut] at hc
    omega
  · intro hr
    have hc : Nat.card G = 20 := by rw [card_aut, hr]
    obtain ⟨M, hM⟩ := DiamondInvolution.modular_group
    have htop : M = ⊤ := eq_of_le_of_card_ge le_top (by
      rw [card_top, hc, Nat.card_congr (Equiv.subtypeEquivRight hM), card_modular])
    exact ⟨hc, fun u => (hM u).mp (htop.symm ▸ mem_top u)⟩

end
end Paper60.SectionEight.Diamond22
