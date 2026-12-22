import MF82Sum
import MF82SmallImage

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

namespace Blocks
variable {I : PicModel ↥(xHFunctionFieldBar N Δ)}

omit [NeZero N] in
theorem move_one (x : JH N Δ) : move (1 : Ga) x = x := by
  change SemilinearAut.ofAlgAut (1 : Ga)⁻¹ • x = x
  rw [inv_one, map_one, one_smul]

omit [NeZero N] in
theorem move_prod (a b : Ga) (x : JH N Δ) : move (a*b) x = move b (move a x) :=
  DFunLike.congr_fun (move_mul a b) x

theorem Cut.move_mem (P : Cut I) (a : Ga) {x : JH N Δ} (hx : x ∈ P.op.range) :
    move a x ∈ P.op.range := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨move a y, DFunLike.congr_fun (P.central _ (move_algebraic I a)) y⟩

theorem norm_two (hc : Nat.card (Deck.group N Δ Δ') = 2)
    (d : Ga) (hd : d ∈ Deck.group N Δ Δ') (hne : d ≠ 1) (x : JH N Δ) :
    Images.norm N Δ Δ' x = x + move d x := by
  let : Fintype H := Fintype.ofFinite H
  let b : H := ⟨d⁻¹, (H).inv_mem hd⟩
  have hb : (1 : H) ≠ b := fun he => hne (inv_eq_one.mp (congrArg Subtype.val he.symm))
  have he : (Finset.univ : Finset H) = {1,b} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc, Finset.card_pair hb]
  unfold Images.norm
  change (∑ a : H, move (a : Ga)⁻¹) x = _
  rw [he, Finset.sum_pair hb]
  change move (1 : Ga)⁻¹ x + move d⁻¹⁻¹ x = _
  rw [inv_one,move_one,inv_inv]

theorem Cut.sign (P : Cut I) (hc : Nat.card (Deck.group N Δ Δ') = 2)
    (d : Ga) (hd : d ∈ Deck.group N Δ Δ') (hne : d ≠ 1) (h : ¬ P.Shared Δ') :
    (∀ x ∈ P.op.range, move d x = -x) ∨ (∀ x ∈ P.op.range, move d x = x) := by
  unfold Shared at h
  by_cases hn : Images.norm N Δ Δ' * P.op = 0
  · left
    rintro _ ⟨x,rfl⟩
    have e : Images.norm N Δ Δ' (P.op x) = 0 := DFunLike.congr_fun hn x
    rw [norm_two hc d hd hne] at e
    exact eq_neg_of_add_eq_zero_right e
  · right
    have he := not_not.mp (fun h₀ => h ⟨hn,h₀⟩)
    rintro _ ⟨x,rfl⟩
    have e : Nat.card (Deck.group N Δ Δ') • P.op x - Images.norm N Δ Δ' (P.op x) = 0 :=
      DFunLike.congr_fun he x
    rw [hc, two_smul, norm_two hc d hd hne] at e
    exact (add_left_cancel (sub_eq_zero.mp e)).symm

/-- On every component not shared, the two compositions agree. -/
theorem Cut.agree (P : Cut I) (hc : Nat.card (Deck.group N Δ Δ') = 2)
    (d : Ga) (hd : d ∈ Deck.group N Δ Δ') (hne : d ≠ 1) (h : ¬ P.Shared Δ')
    (a : Ga) {x : JH N Δ} (hx : x ∈ P.op.range) :
    move (a*d) x = move (d*a) x := by
  rw [move_prod,move_prod]
  rcases P.sign hc d hd hne h with hs | hs
  · erw [hs _ (P.move_mem a hx), hs _ hx, map_neg]
  · erw [hs _ (P.move_mem a hx), hs _ hx]

end Blocks

end Paper60.Forget
