import Paper60.Level63FiniteAutomorphisms
import Paper60.SectionEight.Central48Hurwitz
import Paper60.SectionEight.DiamondInvolution
import Paper60.SectionEight.DiamondUnique
import Paper60.SectionEight.DiamondDeck
import Paper60.SectionEight.DiamondCovers
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

/-! # The central bielliptic involution of X₁(22)

A commuting free diamond of order five forces the number of fixed points
of the involution to be a multiple of five. Riemann–Hurwitz leaves only
ten, so the fixed field has genus one. Uniqueness gives centrality.
-/

namespace Paper60.SectionEight.DiamondFixed

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Subgroup MulAction
open scoped Manifold ContDiff

noncomputable section
section
variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

local instance : MulAction B X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem involution_formula (hg : genus ℂ FX = 6) (u : B) (hu : orderOf u = 2) :
    {x : X | u x = x}.Finite ∧ 4 * genus ℂ (IntermediateField.fixedField
      ((zpowers u).map autField.toMonoidHom)) + Nat.card {x : X | u x = x} = 14 := by
  have : Finite (zpowers u) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hu]; decide)
  obtain ⟨hf, h⟩ := Central48.hurwitz_fixed_field (zpowers u) (mem_zpowers u)
    (by rw [hu]; decide) (fun _ hv _ _ => hv)
  rw [hg, Nat.card_zpowers, hu] at h
  norm_num only [Nat.cast_ofNat] at h
  exact ⟨hf, by omega⟩

theorem central_of_free (hg : genus ℂ FX = 6) (w d : B) (hw : orderOf w = 2)
    (hd : orderOf d = 5) (hfree : ∀ x, d x ≠ x) (hwd : Commute w d) :
    w ∈ center B ∧ Nat.card {x : X | w x = x} = 10 ∧
    genus ℂ (IntermediateField.fixedField ((zpowers w).map autField.toMonoidHom)) = 1 := by
  obtain ⟨hf, h⟩ := involution_formula hg w hw
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Finite (fixedBy X w) := hf
  have hle : zpowers d ≤ centralizer {w} :=
    zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hwd.symm)
  have hc := Central48.fixed_mod hd (S := fixedBy X w) (by
    intro g hg x hx
    rw [mem_fixedBy, ← mul_smul, ← (mem_centralizer_singleton_iff.mp (hle hg)).eq,
      mul_smul, mem_fixedBy.mp hx])
  have h0 : fixedBy X d = ∅ := Set.eq_empty_of_forall_notMem hfree
  rw [h0, Set.inter_empty, show Nat.card (∅ : Set X) = 0 by simp] at hc
  have hdvd : 5 ∣ Nat.card {x : X | w x = x} := Nat.modEq_zero_iff_dvd.mp hc
  have hn : Nat.card {x : X | w x = x} = 10 := by omega
  refine ⟨mem_center_iff.mpr fun g => ?_, hn, by omega⟩
  let v := g * w * g⁻¹
  have hv : orderOf v = 2 := ((MulAut.conj g).orderOf_eq w).trans hw
  have he : Nat.card {x : X | w x = x} = Nat.card {x : X | v x = x} := by
    refine Nat.card_congr (Equiv.subtypeEquiv g.toEquiv fun x => ?_)
    change w x = x ↔ g (w (g.symm (g x))) = g x
    rw [g.symm_apply_apply]
    exact g.injective.eq_iff.symm
  have hv' := (involution_formula hg v hv).2
  exact mul_inv_eq_iff_eq_mul.mp (DiamondUnique.unique hg v w hv hw (by omega) (by omega))
end

open Paper60.Analytic
open NormalizerLean (pmOne)

abbrev H := gammaDelta 22 (pmOne 22)
abbrev X := Curve H
abbrev G := Aut H

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ (MeromorphicFunction X) = 6 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans DiamondCovers.genus_x1_22)

theorem central_22 : ∃ w : G, IsModular w ∧ orderOf w = 2 ∧ w ∈ center G ∧
    Nat.card {x : X | w x = x} = 10 ∧
    genus ℂ (IntermediateField.fixedField ((zpowers w).map autField.toMonoidHom)) = 1 := by
  obtain ⟨w, d, hm, hw, _, hne, hd, hc⟩ := DiamondInvolution.witnesses
  let h := (le_top : pmOne 22 ≤ ⊤)
  have hcard : Nat.card (DiamondDeck.group h) = 5 :=
    (DiamondDeck.card_group h DiamondCovers.cover_22.2).trans DiamondCovers.cover_22.1
  have : Finite (DiamondDeck.group h) := Nat.finite_of_card_ne_zero (by omega)
  have hdvd := (DiamondDeck.group h).orderOf_dvd_natCard (show d ∈ DiamondDeck.group h from hd)
  rw [hcard] at hdvd
  have ho := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd).resolve_left
    (mt orderOf_eq_one_iff.mp hne)
  exact ⟨w, hm, hw, central_of_free genus_field w d hw ho
    (DiamondDeck.free h DiamondCovers.cover_22.2 hd hne) hc⟩

end
end Paper60.SectionEight.DiamondFixed
