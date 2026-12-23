import CMPrimes
import Theorems.Thm_AlgebraicCurve_CurveModel_exists_representsRelSubPic_abelJacobi_of_isAlgClosed
import Theorems.Thm_AlgebraicCurve_Pic0_exists_schemeHomOver_pushforwardAlong_of_representsRelSubPic

/-! A represented Picard scheme with the actual Abel–Jacobi marking, retained
so that the same point equivalences can be used in several pushforwards. -/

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

open CategoryTheory.MonoidalCategory

variable {F E : Type} [Field F] [Algebra Qbar F] [Field E] [Algebra Qbar E]

structure PicModel (F : Type) [Field F] [Algebra Qbar F] where
  C : CurveModel Qbar F
  s : SchemeHomOver (𝟙 base) C.toBase
  D : RelativePic0Designation Qbar C.toBase
  rep : RepresentsRelSubPic C.toBase s (algEquivZeroCut C.toBase s) D
  aj : SchemeHomOver C.toBase D.toBase
  zero : s.1 ≫ aj.1 = D.zeroSection
  fibres : ∀ (k : Type) [Field k] (t : Spec (CommRingCat.of k) ⟶ base)
      (x : SchemeHomOver t C.toBase),
    Nonempty ((rep.poincare.pullbackAlong (compPt x aj)).L ≅
      (RelEffCartierDiv.ofPoint C.toBase x.1 x.2).lineBundle ⊗
        (RelEffCartierDiv.ofPoint C.toBase (t ≫ s.1)
          ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.2).trans (Category.comp_id t)))).idealModule)
  abelian : AbelianSchemePropertyBundle Qbar D.toBase
  pts : Pic0 Qbar F ≃ SchemeHomOver (𝟙 base) D.toBase
  add : ∀ x y, pts (x + y) =
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut C.toBase s) rep).mul _
      (pts x) (pts y)
  norm : ∀ x : SchemeHomOver (𝟙 base) C.toBase,
    ∃ d : Divisor.degZero (K := Qbar) (F := F),
      (d : Divisor Qbar F) = Finsupp.single (C.pointEquivPlace x) 1 -
        Finsupp.single (C.pointEquivPlace s) 1 ∧ (pts (Pic0.mk d)).1 = x.1 ≫ aj.1

namespace PicModel
variable (J : PicModel F)

abbrev law : RelativeGroupLaw Qbar J.D.toBase :=
  RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut J.C.toBase J.s) J.rep

theorem comm : J.law.IsCommutative :=
  RepresentsRelSubPic.relativeGroupLaw_isCommutative
    (P := algEquivZeroGroupCut J.C.toBase J.s) J.rep

theorem exists_on [IsCurveOver Qbar F] (C : CurveModel Qbar F)
    (s : SchemeHomOver (𝟙 base) C.toBase) : Nonempty (PicModel F) := by
  obtain ⟨D, r, a, hs, hp, hc, h0, h, pts, add, norm⟩ :=
    CurveModel.exists_representsRelSubPic_abelJacobi_of_isAlgClosed Qbar F C s
  refine ⟨⟨C, s, D, r, a, h0, h, ⟨hs, hp, ?_, ?_⟩, pts, add, norm⟩⟩
  · intro x
    have := isConnected_range (D.toBase.fiberι x).continuous
    rwa [Scheme.Hom.range_fiberι] at this
  · exact ⟨RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut C.toBase s) r⟩

abbrev push (φ : E →ₐ[Qbar] F) (hφ : φ.toRingHom.IsIntegral)
    (d : Divisor.degZero (K := Qbar) (F := F)) : Divisor.degZero (K := Qbar) (F := E) :=
  ⟨Divisor.pushforwardAlong φ hφ d, Divisor.pushforwardAlong_mem_degZero φ hφ d.2⟩

theorem push_hom [IsCurveOver Qbar F] [IsCurveOver Qbar E] (I : PicModel E)
    (φ : E →ₐ[Qbar] F) (hφ : φ.toRingHom.IsIntegral) :
    ∃ a : SchemeHomOver J.D.toBase I.D.toBase, Respects J.law I.law a ∧
      ∀ d : Divisor.degZero (K := Qbar) (F := F),
        compPt (J.pts (Pic0.mk d)) a = I.pts (Pic0.mk (push φ hφ d)) := by
  obtain ⟨a, ha, e⟩ := Pic0.exists_schemeHomOver_pushforwardAlong_of_representsRelSubPic
    Qbar E I.C I.s I.D I.rep I.aj I.zero I.fibres
    F J.C J.s J.D J.rep J.aj J.zero J.fibres φ hφ
  exact ⟨a, ha, fun d => Subtype.ext (e I.pts J.pts I.add I.norm J.add J.norm d).symm⟩

end PicModel

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

def PicModel.fourier (I : PicModel ↥(xHFunctionFieldBar N Δ)) : JacobianPoints Δ I.law :=
  ⟨I.abelian, I.comm, I.pts, I.add⟩

#print axioms PicModel.push_hom

end
end Paper60.CMComparison
