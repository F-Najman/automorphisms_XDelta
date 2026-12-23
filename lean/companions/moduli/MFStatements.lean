import MFStructure
import MF91Group
import MF82Deck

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

open MarkedCurve Weber

/-- On geometric points this is literally postcomposition with the rational map. -/
def forgetPoint (x : Pt R) : Pt S :=
  ⟨x.val ≫ (rational h R S).map, by rw [Category.assoc,(rational h R S).overBase,x.property]⟩

/-- Commutation on the base changes to the algebraic closure. -/
def LiesOver (u : CurveAut R) (v : CurveAut S) : Prop :=
  u.val.hom ≫ (geometric h R S).map = (geometric h R S).map ≫ v.val.hom

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L) (J' : JMap N Δ' κ S.model L)
    (ι : Qbar →ₐ[ℚ] ℂ)

/-- The compact forgetful morphism, its pullback, both fibres of the moduli description
and the degrees over the two constant fields. -/
def Forgetful : Prop :=
  IsFinite (rational h R S).map ∧ Flat (rational h R S).map ∧
  (∀ y : S.model.C, (rational h R S).map.finrank y = Δ.relIndex Δ') ∧
  (rational h R S).map ≫ J'.map = J.map ∧
  IsPullback (geometric h R S).map R.projection S.projection (rational h R S).map ∧
  Induces (geom R) (geom S) (geometric h R S).map (fourierForget N h).toRingHom ∧
  (∀ y : (geom S).C, (geometric h R S).map.finrank y = Δ.relIndex Δ') ∧
  (∀ x, S.OverInfinity J' (forgetPoint h R S x) ↔ R.OverInfinity J x) ∧
  (∀ x, Weighted.realize ι S (forgetPoint h R S x) =
    Subgroup.compactifiedQuotientMap (Mark.projective_le h) (Weighted.realize ι R x)) ∧
  (∀ a : Classes N Δ, forgetPoint h R S (moduli R hs J ι a).val =
    (moduli S (h hs) J' ι (Mark.classesMap h a)).val) ∧
  (∀ (u : CurveAut R) (v : CurveAut S), LiesOver h R S u v ↔
    ∀ f : B Δ', pull R u (fourierForget N h f) = fourierForget N h (pull S v f))

/-- The deck subgroup realized as automorphisms of the geometric fibre. -/
def diamondsOver (Δ' : Subgroup (ZMod N)ˣ) : Subgroup (CurveAut R) :=
  (Deck.group N Δ Δ').comap (pushMulEquiv R).toMonoidHom

/-- The conclusion of Lemma 8.2, with actual commutative squares. -/
def DescentConclusion : Prop :=
  (diamondsOver R Δ').Normal ∧
  (∀ u : CurveAut R, ∃! v : CurveAut S, LiesOver h R S u v) ∧
  ((∀ v : CurveAut S, IsModular ι S v) → ∀ u : CurveAut R, IsModular ι R u)

section Level63
variable {κ₆₃ : CyclotomicField 63 ℚ →ₐ[ℚ] Qbar}
    (X : RationalCurve 63 delta63 κ₆₃) (Y : RationalCurve 63 ⊤ κ₆₃)
    (d : (ZMod 63)ˣ)
local notation "GX" => CurveAut X
local notation "GY" => CurveAut Y
local notation "δ" => diamond X d
local notation "H" => Subgroup.zpowers (δ)
local notation "U" => Equiv.Perm (Fin 4) × Multiplicative (ZMod 2)

/-- Proposition 9.1 for the marked curves. The quotient is induced by this
specific cover, and étaleness is stated both over ℚ and over its closure. -/
def Proposition91 : Prop :=
  genusFF Qbar (xHFunctionFieldBar 63 delta63) = 9 ∧
  genusFF Qbar (xHFunctionFieldBar 63 ⊤) = 5 ∧
  IsFinite (rational le_top X Y).map ∧ Etale (rational le_top X Y).map ∧
  (∀ y : Y.model.C, (rational le_top X Y).map.finrank y = 2) ∧
  IsFinite (geometric le_top X Y).map ∧ Etale (geometric le_top X Y).map ∧
  (∀ y : (geom Y).C, (geometric le_top X Y).map.finrank y = 2) ∧
  orderOf δ = 2 ∧ (∀ u : GX, Commute u δ) ∧
  (∃ e : (GX ⧸ H) ≃* GY, ∀ (u : GX) (v : GY),
    e (QuotientGroup.mk u) = v ↔ LiesOver le_top X Y u v) ∧
  Nonempty (GY ≃* U) ∧
  (∀ v : GY, Nat.card {u : GX // LiesOver le_top X Y u v} = 2) ∧
  Nat.card GX = 96 ∧ Nat.card GY = 48 ∧
  Nat.card {u : GX // IsModular ι X u} = 48 ∧
  Nat.card {v : GY // IsModular ι Y v} = 24
end Level63

end Paper60.Forget
