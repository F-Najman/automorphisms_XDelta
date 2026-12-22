import Paper60Maps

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

open Weber MarkedCurve CMComparison
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

/-! Literal forms of the main assertions for review on a single import. -/

example (h : Δ ≤ Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L) (J' : JMap N Δ' κ S.model L)
    (ι : Qbar →ₐ[ℚ] ℂ) :
    IsFinite (rational h R S).map ∧ Flat (rational h R S).map ∧
    (∀ y : S.model.C, (rational h R S).map.finrank y = Δ.relIndex Δ') ∧
    (rational h R S).map ≫ J'.map = J.map ∧
    IsPullback (geometric h R S).map R.projection S.projection (rational h R S).map ∧
    (∀ a : Classes N Δ, forgetPoint h R S (moduli R hs J ι a).val =
      (moduli S (h hs) J' ι (Mark.classesMap h a)).val) := by
  obtain ⟨a,b,c,d,e,_,_,_,_,t,_⟩ := forgetful h R S hs J J' ι
  exact ⟨a,b,c,d,e,t⟩

example {κ : CyclotomicField 63 ℚ →ₐ[ℚ] Qbar}
    (X : RationalCurve 63 delta63 κ) (Y : RationalCurve 63 ⊤ κ)
    (ι : Qbar →ₐ[ℚ] ℂ) (d : (ZMod 63)ˣ) (hd : d ∉ delta63) :
    genusFF Qbar (xHFunctionFieldBar 63 delta63) = 9 ∧
    Etale (rational le_top X Y).map ∧ Etale (geometric le_top X Y).map ∧
    (∀ u : CurveAut X, Commute u (diamond X d)) ∧
    (∃ e : (CurveAut X ⧸ Subgroup.zpowers (diamond X d)) ≃* CurveAut Y,
      ∀ (u : CurveAut X) (v : CurveAut Y), e (QuotientGroup.mk u) = v ↔
        u.val.hom ≫ (geometric le_top X Y).map = (geometric le_top X Y).map ≫ v.val.hom) ∧
    Nonempty (CurveAut Y ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) ∧
    Nat.card (CurveAut X) = 96 ∧ Nat.card {u : CurveAut X // IsModular ι X u} = 48 := by
  obtain ⟨g,_,_,e,_,_,f,_,_,z,q,s,_,a,_,b,_⟩ := proposition91 X Y ι d hd
  exact ⟨g,e,f,z,q,s,a,b⟩

example (h : Δ < Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ genusFF Qbar (B Δ'))
    (hyp :
      (∃ I : PicModel (B Δ), I.C = R.fibre.model ∧
        ∃ (C : Factor I.fourier (Images.norm N Δ Δ'))
          (D : Factor I.fourier (Images.complement N Δ Δ')),
        ∀ a : SchemeHomOver C.b D.b, Respects C.law D.law a → a = D.law.one C.b) ∨
      (Δ.relIndex Δ' = 2 ∧ ∃ I : PicModel (B Δ), I.C = R.fibre.model ∧
        ∃ (s : AddMonoid.End (JH N Δ)) (A : Factor I.fourier s) (d : ℕ),
          s.range = (⨆ P : Blocks.Cut I, ⨆ (_ : P.Primitive ∧
            Images.norm N Δ Δ' * P.op ≠ 0 ∧ Images.complement N Δ Δ' * P.op ≠ 0), P.op.range) ∧
          SmoothOfRelativeDimension d A.b ∧ 2 * d < genusFF Qbar (B Δ) - 1)) :
    (diamondsOver R Δ').Normal ∧
    (∀ u : CurveAut R, ∃! v : CurveAut S,
      u.val.hom ≫ (geometric h.le R S).map = (geometric h.le R S).map ≫ v.val.hom) ∧
    ((∀ v : CurveAut S, IsModular ι S v) → ∀ u : CurveAut R, IsModular ι R u) :=
  lemma82 h R S hs ι hg hyp

end Paper60.Forget

namespace Paper60.OggPort.Scan.Exact
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec
open scoped Classical

example {n : ℕ} [NeZero n] : count n 0 =
    Nat.card {Δ : Subgroup (ZMod n)ˣ // (-1 : (ZMod n)ˣ) ∈ Δ ∧ 2 ≤ Δ.index ∧
      -1 ≤ ∑ χ : deltaCharacters Δ, (2 * paperScore n (EvenCharacterTypes.code n χ.val) -
        (Module.finrank ℂ (actualSpace n χ.val) : ℤ))} := by
  rw [count_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro Δ
  simp only [Fails, perDelta, excess, not_lt, true_or, and_true]

example : levels = [207, 216, 225, 240, 243, 252, 256, 279, 288, 300, 320, 324, 336, 351, 360, 363, 375, 378, 384, 392, 400, 432, 441, 480, 486, 504, 512, 540, 567, 576, 600, 640, 648, 675, 720, 756, 768, 784, 800, 864, 900, 972, 1024, 1080, 1152, 1296, 1440, 1536, 1728, 2304, 2592, 3072, 3456, 4608, 6912] := by decide +kernel

example : (levels.map fun n => count n 0).sum = 63 ∧
    badLevels.length = 26 ∧ goodLevels.length = 29 ∧ AllPass 6912 ∧
    (∀ n ∈ goodLevels, AllPass n) ∧
    ∀ n ∈ levels, ∀ [NeZero n] (Δ : Subgroup (ZMod n)ˣ),
      Fails Δ → Δ.index = 2 ∨ Δ.index = 3 ∨ Δ.index = 4 := by
  obtain ⟨_,_,a,b,c,_,d,e,_⟩ := proposition610
  exact ⟨a,b,c,checked_6912,d,e⟩

end Paper60.OggPort.Scan.Exact

#print axioms Paper60.Forget.forgetful
#print axioms Paper60.Forget.proposition91
#print axioms Paper60.Forget.lemma82
#print axioms Paper60.OggPort.Scan.Exact.proposition610
