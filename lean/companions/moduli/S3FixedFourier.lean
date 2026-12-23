import S3FixedCurve
import S3FixedDimensions

/-! # The use of Lemma 3.3 in Corollary 3.4

The restriction to a sufficiently large abelian subvariety distinguishes
any two automorphisms of the curve. Apply this to the existing non-CM
factor on the same represented Fourier Jacobian over the algebraic closure. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60
open OggHecke OggPort CMComparison SectionSeven
open AlgebraicCurve ModularCurve CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "compPt" => NeronModelInfra.schemeHomOverComp

namespace Fixed
section General
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
local notation "base" => Spec (CommRingCat.of K)

/-- Two automorphisms agreeing on an abelian subvariety of dimension greater
than half the genus plus one half are equal. We do not need to assume that
either automorphism preserves the subvariety. -/
theorem eq_of_restriction (hF : TauCeti.IsFunctionField K F) (hg : 2 ≤ genusFF K F)
    {C : CurveModel K F} {s : SchemeHomOver (𝟙 base) C.toBase} (J : Jacobian C s)
    {A : Scheme.{0}} {f : A ⟶ base} (L : RelativeGroupLaw K f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (d : ℕ) [SmoothOfRelativeDimension d f] (hd : genusFF K F + 1 < 2 * d)
    (i : SchemeHomOver f J.D.toBase) [IsClosedImmersion i.val]
    (hi : IsHom L J.law i.val i.property)
    (u v : C.C ≅ C.C) (hu : u.hom ≫ C.toBase = C.toBase) (hv : v.hom ≫ C.toBase = C.toBase)
    (hrest : i.1 ≫ (J.induced hF u hu).hom = i.1 ≫ (J.induced hF v hv).hom) :
    u = v := by
  obtain ⟨σ, hσ⟩ :=
    CurveModel.exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
      K F C C u hu
  obtain ⟨τ, hτ⟩ :=
    CurveModel.exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
      K F C C v hv
  suffices σ = τ by
    apply iso_ext C u v hu hv
    intro x
    rw [hσ, hτ, this]
  by_contra hne
  have hn : τ⁻¹ * σ ≠ 1 := fun e => hne (inv_mul_eq_one.mp e).symm
  have he := ((J.induced_iff u hu σ hσ _).mp (J.induced_spec hF u hu)).2
  have he' := ((J.induced_iff v hv τ hτ _).mp (J.induced_spec hF v hv)).2
  let j := fun x : SchemeHomOver (𝟙 base) f => J.pts.symm (compPt x i)
  have hj (x : SchemeHomOver (𝟙 base) f) : J.pts (j x) = compPt x i :=
    J.pts.apply_symm_apply _
  apply hd.not_ge
  apply lemma33 L hc hA d hF hg (τ⁻¹ * σ) hn j
  · intro x y heq
    have e := congrArg J.pts heq
    rw [hj, hj] at e
    exact Subtype.ext ((cancel_mono i.val).mp (congrArg Subtype.val e))
  · intro x y
    apply J.pts.injective
    rw [hj, J.add, hj, hj]
    exact hi _ _ _
  · intro x
    rw [mul_smul, inv_smul_eq_iff]
    apply J.pts.injective
    apply Subtype.ext
    rw [← he, ← he', hj]
    change (x.1 ≫ i.1) ≫ _ = (x.1 ≫ i.1) ≫ _
    rw [Category.assoc, Category.assoc, hrest]

end General
end Fixed

local notation "Qbar" => AlgebraicClosure ℚ

namespace CMComparison.PicModel
variable {F : Type} [Field F] [Algebra Qbar F]

/-- Retain all the data of the Fourier model, including its very same
Abel–Jacobi map, group law and point equivalence. -/
abbrev asFixed (I : PicModel F) : Fixed.Jacobian I.C I.s :=
  ⟨I.D, I.rep, I.aj, I.zero, I.fibres, I.abelian, I.pts, I.add, I.norm⟩

end CMComparison.PicModel

namespace Fixed
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ)
  (C : Factor I.fourier A.op) (D : Factor I.fourier (complement A.scale A.op))
  (u v : I.C.C ≅ I.C.C) (hu : u.hom ≫ I.C.toBase = I.C.toBase)
  (hv : v.hom ≫ I.C.toBase = I.C.toBase)

local notation "g" => Analytic.genus (gammaDelta N Δ)
local notation "ff" => And.left (intermediateFourierFieldGenerators N Δ)

/-- Under (CM), agreement of the induced morphisms on the non-CM factor
implies equality of the curve automorphisms. -/
theorem nonCM_detects (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < g - 1)
    (hrest : D.incl.1 ≫ (I.asFixed.induced ff u hu).hom =
      D.incl.1 ≫ (I.asFixed.induced ff v hv).hom) : u = v := by
  let : IsClosedImmersion D.incl.val := D.closed
  let : SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) D.b :=
    D.other_dimension (A := A)
  have hsum := dimension_sum Δ
  refine eq_of_restriction ff ?_ I.asFixed D.law D.comm D.abelian
    (Module.finrank ℂ (nonCMSubspace Δ)) ?_ D.incl D.incl_add u v hu hv hrest
  · rw [Specialization.genusFF_eq_analyticGenus]
    omega
  · rw [Specialization.genusFF_eq_analyticGenus]
    omega

/-- The version with the smooth relative dimension of the CM abelian
subvariety as in the manuscript. -/
theorem geometric_nonCM_detects (c : ℕ) [SmoothOfRelativeDimension c C.b]
    (hcm : 2 * c < g - 1)
    (hrest : D.incl.1 ≫ (I.asFixed.induced ff u hu).hom =
      D.incl.1 ≫ (I.asFixed.induced ff v hv).hom) : u = v := by
  rw [geometric_dimension Δ C.law (C.realization A.image_eq) C.comm C.abelian c] at hcm
  exact nonCM_detects I A D u v hu hv hcm hrest

#print axioms eq_of_restriction
#print axioms nonCM_detects
#print axioms geometric_nonCM_detects

end Fixed
end
end Paper60
