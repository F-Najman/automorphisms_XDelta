import MFProposition91
import MFLemma82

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
variable (h : Δ ≤ Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)

local notation "Pt" A:max => SchemeHomOver Arithmetic.base (A).model.toBase
local notation "geom" A:max => (A).fibre.model

open Weber MarkedCurve
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

/-- Equivariance on all geometric points, including the cusps. -/
theorem forget_galois (r : Gal) (x : Pt R) :
    forgetPoint h R S (Weighted.act R r x) = Weighted.act S r (forgetPoint h R S x) :=
  Subtype.ext (Category.assoc _ _ _)

/-- The diamond square commutes on the whole projective curve. -/
theorem diamond_over (d : (ZMod N)ˣ) :
    LiesOver h R S (diamond R d) (diamond S d) := by
  rw [liesOver_iff]
  intro f
  simp only [diamond, pull_curve]
  rw [← map_inv, ← map_inv]
  exact (forget_diamond h d⁻¹ f).symm

/-- Identify the deck group inside the actual scheme automorphism group. -/
theorem mem_diamondsOver {u : CurveAut R} :
    u ∈ diamondsOver R Δ' ↔ ∃ d ∈ Δ', diamond R d = u := by
  change pushMulEquiv R u ∈ Deck.group N Δ Δ' ↔ _
  rw [Deck.mem_group]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [← (pushMulEquiv R).injective.eq_iff (a := diamond R d), diamond_eq,
    MulEquiv.apply_symm_apply]
  rfl

/-- A common rational j-line and compatible embeddings exist for each forgetful map. -/
theorem exists_forgetful (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) :
    ∃ (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ) (L : CurveModel ℚ (RatFunc ℚ))
      (J : JMap N Δ κ R.model L) (J' : JMap N Δ' κ S.model L) (ι : Qbar →ₐ[ℚ] ℂ),
      Compatible ι κ ∧ Forgetful h R S hs J J' ι := by
  obtain ⟨R⟩ := rationalCurve_nonempty N Δ κ
  obtain ⟨S⟩ := rationalCurve_nonempty N Δ' κ
  obtain ⟨L⟩ := line_nonempty
  obtain ⟨J⟩ := jMap_nonempty N Δ κ R.model L
  obtain ⟨J'⟩ := jMap_nonempty N Δ' κ S.model L
  obtain ⟨ι,hi⟩ := exists_compatible κ
  exact ⟨R,S,L,J,J',ι,hi,forgetful h R S hs J J' ι⟩

/-- The nontrivial operator, maps, curve models and compatible embeddings
can all be chosen simultaneously at 63. -/
theorem exists_proposition91 :
    ∃ (κ : CyclotomicField 63 ℚ →ₐ[ℚ] Qbar) (X : RationalCurve 63 delta63 κ)
      (Y : RationalCurve 63 ⊤ κ) (L : CurveModel ℚ (RatFunc ℚ))
      (J : JMap 63 delta63 κ X.model L) (J' : JMap 63 ⊤ κ Y.model L)
      (ι : Qbar →ₐ[ℚ] ℂ) (d : (ZMod 63)ˣ),
      Compatible ι κ ∧ d ∉ delta63 ∧ Forgetful le_top X Y neg_one_mem_delta63 J J' ι ∧
        Proposition91 ι X Y d := by
  obtain ⟨X,Y,L,J,J',ι,hi,hf⟩ := exists_forgetful le_top neg_one_mem_delta63 (cyclotomicEmbedding 63)
  have hd := Paper60.Level63.HeckeTate.diamondUnit_not_mem
  exact ⟨_,X,Y,L,J,J',ι,_,hi,hd,hf,proposition91 X Y ι _ hd⟩

#print axioms exists_proposition91

end Paper60.Forget
