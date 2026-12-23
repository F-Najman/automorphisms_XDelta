import CMRelative

/-! Compare the two Abel–Jacobi maps by comparing their Poincaré fibres.
The last isomorphism calculation is adapted from FLT's proof of
RelPicard.exists_relativeGroupLaw_abelJacobi_of_representsRelSubPic. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open AlgebraicGeometry.RelPicard
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

open CategoryTheory.MonoidalCategory AlgebraicGeometry.SmoothProperCurve
open P2MW.S_AlgebraicGeometry_RelPicard_exists_relativeGroupLaw_abelJacobi_of_representsRelSubPic.AlgebraicGeometry.RelPicard

open scoped CategoryTheory.MonObj

section Projection
variable (R : Type) [CommRing R] [Algebra R Qbar]
    {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)

local notation "cK" => baseChange R c Qbar
local notation "εK" => sectionBaseChange (R := R) Qbar ε
local notation "DK" => D.baseChange Qbar
local notation "iK" => specMap R Qbar
local notation "prC" => pullback.fst c iK
local notation "prD" => pullback.fst D.toBase iK

theorem projection_compat
    (h' : RepresentsRelSubPic cK εK (algEquivZeroCut cK εK) DK)
    (hp : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε Qbar
      (h.poincare.pullbackAlong ⟨prD, pullback.condition⟩)).L))
    (aj' : SchemeHomOver cK (DK).toBase)
    (hf : ∀ (x : SchemeHomOver (𝟙 base) cK),
      Nonempty ((h'.poincare.pullbackAlong (compPt x aj')).L ≅
        (RelEffCartierDiv.ofPoint cK x.1 x.2).lineBundle ⊗
          (RelEffCartierDiv.ofPoint cK (𝟙 _ ≫ (εK).1)
            ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) (εK).2).trans (Category.comp_id _)))).idealModule)) :
    ∃ (L : RelativeGroupLaw R D.toBase) (aj : SchemeHomOver c D.toBase)
        (p : SchemeHomOver (𝟙 base) (DK).toBase ≃ SchemeHomOver iK D.toBase),
      (∀ a, (p a).1 = a.1 ≫ prD) ∧
      (∀ a b, p ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut cK εK) h').mul _
        a b) = L.mul iK (p a) (p b)) ∧
      ∀ x : SchemeHomOver (𝟙 base) cK, (p (compPt x aj')).1 = x.1 ≫ prC ≫ aj.1 := by
  obtain ⟨aj, _, hajP⟩ := exists_abelJacobi_of_representsRelSubPic R c ε D h
  obtain ⟨Θ, hΘ1, hΘmul, hΘP⟩ := baseChange_points_mul_poincare_compat R c ε D h Qbar h' hp
  let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
  let p := (schemeHomOverEquivOverHom (𝟙 base) (DK).toBase).trans Θ
  refine ⟨L, aj, p, fun a => hΘ1 _, fun a b => ?_, fun xK => ?_⟩
  · let _ := (show RepresentsRelSubPic cK εK (algEquivZeroGroupCut cK εK).toSubPicCondition DK
      from h').grpObj
    change Θ (schemeHomOverToOverHom (overHomToSchemeHomOver
      (schemeHomOverToOverHom a * schemeHomOverToOverHom b))) = _
    rw [schemeHomOverToOverHom_overHomToSchemeHomOver]
    exact hΘmul _ _
  · let xR : SchemeHomOver iK c :=
      ⟨xK.1 ≫ prC,
        (Category.assoc _ _ _).trans ((congrArg (xK.1 ≫ ·) pullback.condition).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ iK) xK.2).trans (Category.id_comp _))))⟩
    obtain ⟨iR⟩ := hajP Qbar iK xR
    obtain ⟨iΘ⟩ := hΘP (schemeHomOverToOverHom (compPt xK aj'))
    obtain ⟨iM⟩ := DictGlue.nonempty_pullback_κ_inv_pointsSubBasepointModule_iso R c ε Qbar xK
    have hAJ : Nonempty ((h'.poincare.pullbackAlong (compPt xK aj')).L ≅
        pointsSubBasepointModule (a := cK) εK [xK]) := by
      have hs' : RelEffCartierDiv.ofPoint cK (𝟙 _ ≫ (εK).1)
          ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) (εK).2).trans (Category.comp_id _))) =
          RelEffCartierDiv.ofPoint cK (εK).1 (εK).2 :=
        RelEffCartierDiv.ofPoint_congr cK (Category.id_comp _) _ _
      have h2 := hf xK
      rw [hs'] at h2
      simp only [pointsSubBasepointModule_cons, pointsSubBasepointModule_nil, pointSubBasepointModule]
      exact ⟨h2.some ≪≫ (ρ_ _).symm⟩
    have key : p (compPt xK aj') = compPt xR aj := by
      apply h.ext_of_iso iK
      exact ⟨iΘ ≪≫ (Scheme.Modules.pullback (BaseChange.κ c Qbar (𝟙 _)).inv).mapIso hAJ.some ≪≫
        iM ≪≫ iR.symm⟩
    rw [key]
    exact Category.assoc _ _ _

end Projection

#print axioms projection_compat

end
end Paper60.CMComparison
