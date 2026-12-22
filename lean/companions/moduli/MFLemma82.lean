import MF82Sign
import MF82A

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "K" d:max => ↥(twistedInvariants N d κ)

open Paper60.CMComparison GoodReductionJacobian
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel (B Δ)
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "H" => Deck.group N Δ Δ'
local notation "Ga" => ((B Δ) ≃ₐ[Qbar] (B Δ))

open Blocks
/-- The commutator has image in S after subtracting the identity. -/
theorem commutator_image (I : PicModel ↥(xHFunctionFieldBar N Δ))
    (hc : Nat.card (Deck.group N Δ Δ') = 2)
    (d : Ga) (hd : d ∈ Deck.group N Δ Δ') (hne : d ≠ 1) (a : Ga) (x : JH N Δ) :
    move (a*d*(d*a)⁻¹) x - x ∈ sharedPart I Δ' := by
  let t := a*d*(d*a)⁻¹
  let f : AddMonoid.End (JH N Δ) := move t - 1
  apply Cut.exhaust (I := I) ((sharedPart I Δ').comap f) _ x
  intro P hp y hy
  change move (a*d*(d*a)⁻¹) y - y ∈ sharedPart I Δ'
  by_cases hs : P.Shared Δ'
  · have le : P.op.range ≤ sharedPart I Δ' :=
      le_iSup_of_le P (le_iSup_of_le (And.intro hp hs) le_rfl)
    exact le (P.op.range.sub_mem (P.move_mem _ hy) hy)
  · rw [move_prod, P.agree hc d hd hne hs a hy, ← move_prod, mul_inv_cancel, move_one, sub_self]
    exact AddSubgroup.zero_mem _

theorem SmallShared.central {R : RationalCurve N Δ κ} (hv : SmallShared R Δ')
    (hg : 2 ≤ genusFF Qbar (B Δ)) (hc : Nat.card (Deck.group N Δ Δ') = 2)
    (d : Ga) (hd : d ∈ Deck.group N Δ Δ') (a : Ga) : Commute a d := by
  by_cases h : d = 1
  · rw [h]; exact Commute.one_right a
  obtain ⟨I,_,s,C,k,he,hs,hk⟩ := hv
  refine mul_inv_eq_one.mp (eq_one_of_small_image C k hg hk (a*d*(d*a)⁻¹) ?_)
  intro x
  rw [he]
  exact commutator_image I hc d hd h a x

/-- Lemma 8.2(b). The smallness hypothesis only concerns the shared
geometric isotypic components, counted with their full multiplicities. -/
theorem lemma82b (h : Δ < Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ genusFF Qbar (B Δ')) (hc : Δ.relIndex Δ' = 2) (hv : SmallShared R Δ') :
    DescentConclusion h.le R S ι := by
  apply descent_of_normal h.le R S hs ι
  have he : Nat.card (Deck.group N Δ Δ') = 2 := (Deck.card_group hs).trans hc
  constructor
  intro d hd a
  rw [(hv.central (genus_upstairs h.le hg) he d hd a).eq, mul_assoc, mul_inv_cancel, mul_one]
  exact hd

/-- Lemma 8.2 on the marked geometric curves, with both alternatives. -/
theorem lemma82 (h : Δ < Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ genusFF Qbar (B Δ'))
    (hyp : CrossVanishes R Δ' ∨ (Δ.relIndex Δ' = 2 ∧ SmallShared R Δ')) :
    DescentConclusion h.le R S ι := by
  rcases hyp with hv | ⟨hc,hv⟩
  · exact lemma82a h R S hs ι hg hv
  · exact lemma82b h R S hs ι hg hc hv

#print axioms commutator_image
#print axioms SmallShared.central
#print axioms lemma82b
#print axioms lemma82

end Paper60.Forget
