import MF82Image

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

namespace Images

/-- The integral projector scaled by the order of the deck group, cutting out
the characters that are nontrivial on it. -/
def complement (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) : AddMonoid.End (JH N Δ) :=
  Nat.card (Deck.group N Δ Δ') • (1 : AddMonoid.End (JH N Δ)) - norm N Δ Δ'

variable (I : PicModel ↥(xHFunctionFieldBar N Δ))
include I


theorem norm_algebraic (Δ' : Subgroup (ZMod N)ˣ) : I.fourier.Algebraic (Images.norm N Δ Δ') := by
  let := Fintype.ofFinite (Deck.group N Δ Δ')
  suffices ∀ s : Finset (Deck.group N Δ Δ'), I.fourier.Algebraic (∑ a ∈ s, move (a : ((B Δ) ≃ₐ[Qbar] (B Δ)))⁻¹) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact I.fourier.alg_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (move_algebraic I _).add ih

theorem complement_algebraic (Δ' : Subgroup (ZMod N)ˣ) : I.fourier.Algebraic (complement N Δ Δ') := by
  unfold complement
  rw [sub_eq_add_neg]
  refine JacobianPoints.Algebraic.add ?_ (norm_algebraic I Δ').neg
  exact I.fourier.alg_id.zsmul (Int.ofNat (Nat.card (Deck.group N Δ Δ')))

end Images

end Paper60.Forget
