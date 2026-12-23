import Paper60.SectionEight.ThirtyReduction

/-! # The liftable automorphisms of the genus-five curve at level 30

The modular subgroup has 32 elements upstairs and its kernel on the middle
curve consists of the two upper deck transformations. Thus its image
exhausts the 16 modular automorphisms of the intermediate curve.
-/

namespace Paper60.SectionEight.Thirty

open Subgroup TauCeti Paper60.Analytic ClaudeWork.DescentModular ThirtyCovers
open NormalizerLean (pmOne)

noncomputable section
attribute [local instance] finite_aut

abbrev Middle := Aut (gammaDelta 30 D)
abbrev Lower := Aut (gammaDelta 30 ⊤)
abbrev restriction : M →* Middle := descend.comp (inclusion M_le_C)
abbrev U := restriction.range

theorem restriction_ker : restriction.ker = J.subgroupOf M := by
  ext u
  rw [MonoidHom.mem_ker]
  change descend (inclusion M_le_C u) = 1 ↔ _
  rw [← MonoidHom.mem_ker, DiamondDeck.descent_ker]
  rfl

theorem card_U : Nat.card U = 16 := by
  have he := card_ker_mul_card_range restriction
  rw [restriction_ker, Nat.card_congr (subgroupOfEquivOfLe (J_le_K.trans K_le_M)).toEquiv,
    card_J, card_M] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

theorem U_le_range : U ≤ descend.range := by
  rintro _ ⟨u, rfl⟩
  exact ⟨inclusion M_le_C u,rfl⟩

theorem mem_U (v : Middle) : v ∈ U ↔ IsModular v := by
  have hmod (u : U) : IsModular u.val := by
    obtain ⟨v, w, rfl⟩ := u
    exact (DiamondDeck.modular_iff hD cover_upper.2 (mem_zpowers _) (inclusion M_le_C w)).mp
      w.property
  let f : U → {u : Middle // IsModular u} := fun u => ⟨u,hmod u⟩
  have hc : Nat.card {u : Middle // IsModular u} = 16 := table1_modularAutomorphisms 8
  have : Finite {u : Middle // IsModular u} := Nat.finite_of_card_ne_zero (by omega)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun w : {u : Middle // IsModular u} => w.val) he)
  refine ⟨fun h => hmod ⟨v,h⟩, fun h => ?_⟩
  obtain ⟨u,hu⟩ := (hi.bijective_of_nat_card_le (hc.trans card_U.symm).le).2 ⟨v,h⟩
  exact (show u.val = v from congrArg Subtype.val hu) ▸ u.property

def Lifts (v : Middle) := ∃ u : G, ∀ x, forget hD (u x) = v (forget hD x)

theorem lifts_iff (v : Middle) : Lifts v ↔ v ∈ descend.range := by
  constructor
  · rintro ⟨u, hu⟩
    let a : C := ⟨u, DiamondDeck.mem_norm_of_descends hD u v hu⟩
    refine ⟨a, Diffeomorph.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := forget_surjective hD y
    exact (DiamondDeck.descent_apply hD cover_upper.2 a x).symm.trans (hu x)
  · rintro ⟨u, rfl⟩
    exact ⟨u, DiamondDeck.descent_apply hD cover_upper.2 u⟩

theorem lifts_modular {v : Middle} (hv : IsModular v) : Lifts v :=
  (lifts_iff v).mpr (U_le_range ((mem_U v).mpr hv))

theorem two_lifts {v : Middle} (hv : Lifts v) :
    Nat.card {u : G // ∀ x, forget hD (u x) = v (forget hD x)} = 2 := by
  obtain ⟨u,hu⟩ := hv
  exact (Nat.card_congr (DiamondModular.liftsEquiv hD u v hu).symm).trans card_J

theorem four_lifts {v : Lower} (hv : IsModular v) :
    Nat.card {u : G // ∀ x, forget (le_top : pmOne 30 ≤ ⊤) (u x) =
        v (forget (le_top : pmOne 30 ≤ ⊤) x)} = 4 :=
  (DiamondModular.card_lifts (by decide) (by decide) v hv).trans DiamondCovers.cover_30.1

/-- It suffices to exclude nonmodular lifts on the genus-five quotient. -/
theorem classification_iff_lifts :
    (Nat.card (Aut (gammaDelta 30 (pmOne 30))) = 32 ∧
      ∀ u : Aut (gammaDelta 30 (pmOne 30)), IsModular u) ↔
      ∀ v : Middle, Lifts v → IsModular v := by
  refine ⟨fun h v hv => ?_, fun h => classification_iff.mpr ?_⟩
  · obtain ⟨u, hu⟩ := hv
    exact (isModular_iff_of_descends (mem_zpowers _) hD u v hu).mp (h.2 u)
  · have he : descend.range = U := le_antisymm
      (fun v hv => (mem_U v).mpr (h v ((lifts_iff v).mpr hv))) U_le_range
    rw [he, card_U]

end
end Paper60.SectionEight.Thirty
