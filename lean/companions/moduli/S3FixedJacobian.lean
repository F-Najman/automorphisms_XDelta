import S3FixedExt
import S3FixedPoints
import Theorems.Thm_AlgebraicCurve_CurveModel_exists_representsRelSubPic_abelJacobi_of_isAlgClosed
import Theorems.Thm_AlgebraicCurve_Pic0_exists_schemeHomOver_pushforwardAlong_of_representsRelSubPic
import Theorems.Thm_AlgebraicCurve_Divisor_pushforwardAlong_pullbackAlong_of_surjective
import Theorems.Thm_AlgebraicCurve_Divisor_pullbackAlong_algEquiv_eq_ofAlgAut_smul
import Theorems.Thm_AlgebraicGeometry_Smooth_isReduced_of_isReduced_of_isLocallyNoetherian

/-! # The automorphism induced on the Jacobian in Lemma 3.3

The model includes the representing Picard scheme and the Abel–Jacobi
normalization of its geometric points. The endomorphism realizing the action
on divisor classes is obtained by pushforward along the inverse field map.
Its inverse is constructed by the same argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Fixed
open AlgebraicCurve CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open AlgebraicGeometry.RelPicard CategoryTheory.MonoidalCategory
open scoped Classical
noncomputable section

local notation "compPt" => NeronModelInfra.schemeHomOverComp

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
local notation "base" => Spec (CommRingCat.of K)

/-- An actual representative for the identity component of the Picard functor,
with divisor classes identified by the Abel–Jacobi map based at `s`. -/
structure Jacobian (C : CurveModel K F) (s : SchemeHomOver (𝟙 base) C.toBase) where
  D : RelativePic0Designation K C.toBase
  rep : RepresentsRelSubPic C.toBase s (algEquivZeroCut C.toBase s) D
  aj : SchemeHomOver C.toBase D.toBase
  zero : s.1 ≫ aj.1 = D.zeroSection
  fibres : ∀ (k : Type) [Field k] (t : Spec (CommRingCat.of k) ⟶ base)
      (x : SchemeHomOver t C.toBase),
    Nonempty ((rep.poincare.pullbackAlong (compPt x aj)).L ≅
      (RelEffCartierDiv.ofPoint C.toBase x.1 x.2).lineBundle ⊗
        (RelEffCartierDiv.ofPoint C.toBase (t ≫ s.1)
          ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.2).trans (Category.comp_id t)))).idealModule)
  abelian : AbelianSchemePropertyBundle K D.toBase
  pts : Pic0 K F ≃ SchemeHomOver (𝟙 base) D.toBase
  add : ∀ x y, pts (x + y) =
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut C.toBase s) rep).mul _
      (pts x) (pts y)
  norm : ∀ x : SchemeHomOver (𝟙 base) C.toBase,
    ∃ d : Divisor.degZero (K := K) (F := F),
      (d : Divisor K F) = Finsupp.single (C.pointEquivPlace x) 1 -
        Finsupp.single (C.pointEquivPlace s) 1 ∧ (pts (Pic0.mk d)).1 = x.1 ≫ aj.1

/-- Homomorphism of relative group schemes, evaluated on every test scheme. -/
def IsHom {X Y : Scheme.{0}} {f : X ⟶ base} {g : Y ⟶ base}
    (L : RelativeGroupLaw K f) (M : RelativeGroupLaw K g) (a : X ⟶ Y)
    (ha : a ≫ g = f) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ base) (x y : SchemeHomOver t f),
    compPt (L.mul t x y) ⟨a, ha⟩ = M.mul t (compPt x ⟨a, ha⟩) (compPt y ⟨a, ha⟩)

namespace Jacobian
variable {C : CurveModel K F} {s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) C.toBase}
    (J : Jacobian C s)

abbrev law : RelativeGroupLaw K J.D.toBase :=
  RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut C.toBase s) J.rep

theorem exists_on [IsCurveOver K F] (C : CurveModel K F)
    (s : SchemeHomOver (𝟙 base) C.toBase) : Nonempty (Jacobian C s) := by
  obtain ⟨D, r, a, hs, hp, hc, h0, h, pts, add, norm⟩ :=
    CurveModel.exists_representsRelSubPic_abelJacobi_of_isAlgClosed K F C s
  refine ⟨⟨D, r, a, h0, h, ⟨hs, hp, ?_, ?_⟩, pts, add, norm⟩⟩
  · intro x
    have := isConnected_range (D.toBase.fiberι x).continuous
    rwa [Scheme.Hom.range_fiberι] at this
  · exact ⟨RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut C.toBase s) r⟩

private theorem realize [IsCurveOver K F] (σ : F ≃ₐ[K] F) :
    ∃ u : SchemeHomOver J.D.toBase J.D.toBase, IsHom J.law J.law u.1 u.2 ∧
      ∀ x, compPt (J.pts x) u = J.pts (σ • x) := by
  let φ := σ.symm.toAlgHom
  have hi : φ.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ σ.symm.surjective
  obtain ⟨u, hu, h⟩ := Pic0.exists_schemeHomOver_pushforwardAlong_of_representsRelSubPic
    K F C s J.D J.rep J.aj J.zero J.fibres F C s J.D J.rep J.aj J.zero J.fibres φ hi
  refine ⟨u, hu, fun x => ?_⟩
  obtain ⟨d, rfl⟩ := Pic0.mk_surjective x
  apply Subtype.ext
  change (J.pts (Pic0.mk d)).1 ≫ u.1 = _
  rw [← h J.pts J.pts J.add J.norm J.add J.norm d, Pic0.smul_mk]
  apply congrArg (fun z => (J.pts (Pic0.mk z)).1)
  apply Subtype.ext
  change Divisor.pushforwardAlong φ hi d = SemilinearAut.ofAlgAut σ • (d : Divisor K F)
  have he := Divisor.pushforwardAlong_pullbackAlong_of_surjective φ hi σ.symm.surjective
    (SemilinearAut.ofAlgAut σ • (d : Divisor K F))
  rw [Divisor.pullbackAlong_algEquiv_eq_ofAlgAut_smul σ.symm hi] at he
  change Divisor.pushforwardAlong φ hi ((SemilinearAut.ofAlgAut σ⁻¹) •
    SemilinearAut.ofAlgAut σ • (d : Divisor K F)) = _ at he
  rwa [map_inv, inv_smul_smul] at he

private theorem cancel (σ τ : F ≃ₐ[K] F) (h : τ * σ = 1)
    (u v : SchemeHomOver J.D.toBase J.D.toBase)
    (hu : ∀ x, compPt (J.pts x) u = J.pts (σ • x))
    (hv : ∀ x, compPt (J.pts x) v = J.pts (τ • x)) :
    u.1 ≫ v.1 = 𝟙 J.D.P := by
  let : Smooth J.D.toBase := J.abelian.smooth
  let : IsProper J.D.toBase := J.abelian.proper
  let : AlgebraicGeometry.IsReduced J.D.P :=
    Smooth.isReduced_of_isReduced_of_isLocallyNoetherian J.D.toBase
  apply hom_ext (q := J.D.toBase) (a := u.1 ≫ v.1) (b := 𝟙 J.D.P)
    (by rw [Category.assoc, v.2, u.2]) (Category.id_comp _)
  intro x
  obtain ⟨z, rfl⟩ := J.pts.surjective x
  rw [Category.comp_id, ← Category.assoc]
  change (compPt (compPt (J.pts z) u) v).1 = _
  rw [hu, hv, ← mul_smul, h, one_smul]

/-- Every field automorphism gives an actual group automorphism on the
represented Jacobian, carrying each divisor class to the transformed class. -/
theorem automorphism [IsCurveOver K F] (σ : F ≃ₐ[K] F) :
    ∃ (u : J.D.P ≅ J.D.P) (hu : u.hom ≫ J.D.toBase = J.D.toBase),
      IsHom J.law J.law u.hom hu ∧
      ∀ x, (J.pts x).1 ≫ u.hom = (J.pts (σ • x)).1 := by
  obtain ⟨u, hu, e⟩ := J.realize σ
  obtain ⟨v, _, e'⟩ := J.realize σ⁻¹
  exact ⟨⟨u.1, v.1, J.cancel _ _ (inv_mul_cancel σ) u v e e',
    J.cancel _ _ (mul_inv_cancel σ) v u e' e⟩, u.2, hu, fun x => congrArg Subtype.val (e x)⟩

#print axioms exists_on
#print axioms automorphism

end Jacobian
end
end Paper60.Fixed
