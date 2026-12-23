import CMPicModel
import Theorems.Thm_AlgebraicGeometry_exists_relJacobian_of_smoothOfRelativeDimension_one_of_finiteMapData
import Definitions.Def_AlgebraicCurve_CurveModelTransport

/-! Retain the representing data during descent, and mark a given representative.
Adapted from the FLT proofs of exists_relJacobian_of_smoothOfRelativeDimension_one_of_finiteMapData
and CurveModel.exists_representsRelSubPic_abelJacobi_of_isAlgClosed. -/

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

open AlgebraicGeometry.SmoothProperCurve CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

theorem exists_rep_D
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m ∧ 𝔉.LevelSetsGenericallyEtale) :
    ∃ D : RelativePic0Designation R c, Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
      Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  obtain ⟨R', _, _, _, _, _, _, n, g, r, hgr, chart, hchart⟩ :=
    AlgebraicGeometry.RelPicard.exists_finite_etale_hasChartSections_of_finiteMapData R c ε h𝔉
  have h𝔉' : ∀ m₀ : ℕ, ∃ 𝔉' : SmoothProperCurve.FiniteMapData (baseChange R c R') (sectionBaseChange R' ε),
      m₀ ≤ 𝔉'.m := fun m₀ => by
    obtain ⟨𝔉, hm, -⟩ := h𝔉 m₀
    obtain ⟨𝔉', -, -, hm', -⟩ := AlgebraicGeometry.SmoothProperCurve.FiniteMapData.exists_baseChange 𝔉 R'
    exact ⟨𝔉', hm' ▸ hm⟩
  have : _root_.IsReduced R' := Algebra.Etale.isReduced_of_isReduced_of_isNoetherianRing R R'
  obtain ⟨D', ⟨h'⟩, hsm, hpr, hgc⟩ :=
    AlgebraicGeometry.RelPicard.exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced R'
      (baseChange R c R') (sectionBaseChange R' ε) h𝔉' n g r hgr chart hchart
  have haff :=
    AlgebraicGeometry.RelPicard.exists_isAffineOpen_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData R'
      (baseChange R c R') (sectionBaseChange R' ε) h𝔉' D' h' hsm hpr hgc
  obtain ⟨D, ⟨hD⟩, hs, hp, hg, -⟩ :=
    AlgebraicGeometry.RelPicard.exists_representsRelSubPic_of_finite_etale_descent_of_finiteMapData R c ε
      (fun m₀ => (h𝔉 m₀).imp fun 𝔉 h => h.1) R' D' h' hsm hpr hgc haff
  exact ⟨D, ⟨hD⟩, hs, hp, hg⟩

open P2MW.S_AlgebraicCurve_CurveModel_exists_representsRelSubPic_abelJacobi_of_isAlgClosed.P2mJacK in
theorem marked_points
    (K : Type) [Field K] [IsAlgClosed K] (F : Type) [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D) :
    ∃ (aj : SchemeHomOver M.toBase D.toBase),
      s.1 ≫ aj.1 = D.zeroSection ∧
      (∀ (K' : Type) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
          (x : SchemeHomOver t M.toBase),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.1 ≫ aj.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)⟩).L ≅
          (RelEffCartierDiv.ofPoint M.toBase x.1 x.2).lineBundle ⊗
            (RelEffCartierDiv.ofPoint M.toBase (t ≫ s.1)
              ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.2).trans (Category.comp_id t)))).idealModule)) ∧
      ∃ pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase,
        (∀ x y : Pic0 K F, pts (x + y) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul _
            (pts x) (pts y)) ∧
        ∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
          ∃ Dv : Divisor.degZero (K := K) (F := F),
            (Dv : Divisor K F) =
              Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
            (pts (Pic0.mk Dv)).1 = x.1 ≫ aj.1 := by
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  have : Algebra.EssFiniteType K F := essFiniteType_of_curveModel M

  obtain ⟨aj, hajs, haj⟩ :=
    AlgebraicGeometry.RelPicard.exists_abelJacobi_of_representsRelSubPic K M.toBase s D h

  obtain ⟨pts, hadd, hnorm, -⟩ :=
    AlgebraicGeometry.RelPicard.exists_pic0_equiv_points_abelJacobi_of_curveModel K M.toBase s D h M
      (Iso.refl M.C) (Category.id_comp _) s (Category.comp_id _)
  refine ⟨aj, hajs, haj,
    pts.trans (schemeHomOverEquivOverHom (𝟙 (Spec (CommRingCat.of K))) D.toBase).symm, ?_, ?_⟩
  · intro x y
    let _ := (show RepresentsRelSubPic M.toBase s (algEquivZeroGroupCut M.toBase s).toSubPicCondition D
      from h).grpObj
    simp only [Equiv.trans_apply, schemeHomOverEquivOverHom_symm_apply]
    rw [hadd x y]
    change _ = overHomToSchemeHomOver (schemeHomOverToOverHom (overHomToSchemeHomOver (pts x)) *
      schemeHomOverToOverHom (overHomToSchemeHomOver (pts y)))
    rw [schemeHomOverToOverHom_overHomToSchemeHomOver, schemeHomOverToOverHom_overHomToSchemeHomOver]
  · intro x
    refine ⟨⟨Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1,
      single_sub_single_mem_degZero _ _⟩, rfl, ?_⟩
    set Dv : Divisor.degZero (K := K) (F := F) :=
      ⟨Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1,
        single_sub_single_mem_degZero _ _⟩ with hDv

    have h1 := hnorm [x] Dv (by simp [hDv])

    have h2 := haj K (𝟙 _) ⟨x.1, x.2⟩

    have hx' : RelEffCartierDiv.ofPoint M.toBase (x.1 ≫ (Iso.refl M.C).hom)
          ((Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) (Category.id_comp M.toBase)).trans x.2)) =
        RelEffCartierDiv.ofPoint M.toBase x.1 x.2 :=
      RelEffCartierDiv.ofPoint_congr M.toBase (Category.comp_id _) _ _
    have hs' : RelEffCartierDiv.ofPoint M.toBase (𝟙 _ ≫ s.1)
          ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) s.2).trans (Category.comp_id _))) =
        RelEffCartierDiv.ofPoint M.toBase s.1 s.2 :=
      RelEffCartierDiv.ofPoint_congr M.toBase (Category.id_comp _) _ _
    have h3 : Nonempty
        (pointsSubBasepointModule (a := M.toBase) s
            ([x].map fun P => (⟨P.1 ≫ (Iso.refl M.C).hom,
              (Category.assoc _ _ _).trans ((congrArg (P.1 ≫ ·) (Category.id_comp M.toBase)).trans P.2)⟩ :
                SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) M.toBase)) ≅
          (RelEffCartierDiv.ofPoint M.toBase x.1 x.2).lineBundle ⊗
            (RelEffCartierDiv.ofPoint M.toBase (𝟙 _ ≫ s.1)
              ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) s.2).trans (Category.comp_id _)))).idealModule) := by
      simp only [List.map_cons, List.map_nil, pointsSubBasepointModule_cons, pointsSubBasepointModule_nil,
        pointSubBasepointModule]
      rw [hx', hs']
      exact ⟨ρ_ _⟩
    have key := h.ext_of_iso (𝟙 _)
      ⟨(pts (Pic0.mk Dv)).left, Over.w (pts (Pic0.mk Dv))⟩
      ⟨x.1 ≫ aj.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)⟩
      ⟨h1.some ≪≫ h3.some ≪≫ h2.some.symm⟩
    exact congrArg Subtype.val key

#print axioms exists_rep_D
#print axioms marked_points

end
end Paper60.CMComparison
