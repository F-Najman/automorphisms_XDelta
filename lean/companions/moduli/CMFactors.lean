import CMAlgebraic
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_image_of_homomorphism
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth
import Theorems.Thm_AlgebraicGeometry_Smooth_isReduced_of_isReduced_of_isLocallyNoetherian
import Theorems.Thm_AlgebraicGeometry_GeometricallyReduced_of_isReduced_of_perfectField

/-! Abelian images in the ambient Jacobian over the algebraic closure of the rationals. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

variable {X Y : Scheme.{0}} {f : X ⟶ base} {g : Y ⟶ base}
    {L : RelativeGroupLaw Qbar f} {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

theorem connected_abelian (h : AbelianSchemePropertyBundle Qbar f) : ConnectedSpace X := by
  apply connectedSpace_iff_univ.mpr
  have hh := h.connectedFibres (IsLocalRing.closedPoint Qbar)
  convert hh using 1
  exact (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _).symm

theorem comp_inj (i : SchemeHomOver g f) [Mono i.val] {T : Scheme.{0}} (t : T ⟶ base) :
    Function.Injective (fun a : SchemeHomOver t g => compPt a i) := by
  intro a b he
  apply Subtype.ext
  exact (cancel_mono i.val).mp (congrArg Subtype.val he)

variable (E : JacobianPoints Δ L)

/-- A subvariety, with both its inclusion and the map onto it from the ambient variety.
The closed immersion is the actual inclusion of this subgroup of divisor classes. -/
structure Factor (u : AddMonoid.End (JH N Δ)) where
  B : Scheme.{0}
  b : B ⟶ base
  law : RelativeGroupLaw Qbar b
  abelian : AbelianSchemePropertyBundle Qbar b
  comm : law.IsCommutative
  incl : SchemeHomOver b f
  closed : IsClosedImmersion incl.val
  incl_add : Respects law L incl
  onto : SchemeHomOver f b
  onto_add : Respects L law onto
  onto_surj : Function.Surjective fun z : SchemeHomOver (𝟙 base) f => compPt z onto
  act : ∀ x, compPt (compPt (E.pts x) onto) incl = E.pts (u x)

variable {E} {u : AddMonoid.End (JH N Δ)}

omit [NeZero N] in
theorem JacobianPoints.Algebraic.factor (hu : E.Algebraic u) : Nonempty (Factor E u) := by
  obtain ⟨σ, hs, hpts⟩ := hu
  let : Smooth f := E.abelian.smooth
  let : IsProper f := E.abelian.proper
  let : AlgebraicGeometry.IsReduced X := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian f
  let : GeometricallyReduced f := GeometricallyReduced.of_isReduced_of_perfectField f
  let : ConnectedSpace X := connected_abelian E.abelian
  obtain ⟨M, hB, hcomm, hcomp, hrange⟩ :=
    L.exists_relativeGroupLaw_image_of_homomorphism E.abelian E.comm L σ hs
  let b := σ.1.imageι ≫ f
  let i : SchemeHomOver b f := ⟨σ.1.imageι, rfl⟩
  let q : SchemeHomOver f b := ⟨σ.1.toImage, by
    change σ.1.toImage ≫ σ.1.imageι ≫ f = f
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, σ.2]⟩
  let : IsClosedImmersion i.val := inferInstanceAs (IsClosedImmersion σ.1.imageι)
  have he : compPt q i = σ := Subtype.ext (Scheme.Hom.toImage_imageι _)
  have hi : Respects M L i := hcomp
  have hq : Respects L M q := by
    intro T t x y
    apply comp_inj i t
    change compPt (compPt _ q) i = compPt (M.mul t _ _) i
    rw [hi, schemeHomOverComp_assoc, schemeHomOverComp_assoc, schemeHomOverComp_assoc,
      he, hs]
  refine ⟨⟨_, b, M, hB, hcomm, i, inferInstance, hi, q, hq, ?_, ?_⟩⟩
  · intro z
    have ran := hrange Qbar
    have ht : Spec.map (CommRingCat.ofHom (algebraMap Qbar Qbar)) = 𝟙 base :=
      Spec.map_id _
    rw [ht] at ran
    obtain ⟨y, hy⟩ := (ran (compPt z i)).mp ⟨z, rfl⟩
    refine ⟨y, comp_inj i (𝟙 base) ?_⟩
    change compPt (compPt y q) i = compPt z i
    rw [schemeHomOverComp_assoc, he]
    exact hy
  · intro x
    rw [schemeHomOverComp_assoc, he, hpts]

namespace Factor
variable (B : Factor E u)

omit [NeZero N] in
theorem mem (x : SchemeHomOver (𝟙 base) B.b) :
    E.pts.symm (compPt x B.incl) ∈ u.range := by
  obtain ⟨z, rfl⟩ := B.onto_surj x
  obtain ⟨w, rfl⟩ := E.pts.surjective z
  exact ⟨w, by rw [B.act, E.pts.symm_apply_apply]; rfl⟩

def points : SchemeHomOver (𝟙 base) B.b ≃ u.range :=
  Equiv.ofBijective (fun z => ⟨E.pts.symm (compPt z B.incl), B.mem z⟩) (by
    constructor
    · let : IsClosedImmersion B.incl.val := B.closed
      intro x y he
      exact comp_inj B.incl _ (E.pts.symm.injective (congrArg Subtype.val he))
    · rintro ⟨_, w, rfl⟩
      exact ⟨compPt (E.pts w) B.onto, Subtype.ext (by
        change E.pts.symm (compPt _ _) = u w
        rw [B.act, E.pts.symm_apply_apply])⟩)

omit [NeZero N] in
theorem points_apply (x : SchemeHomOver (𝟙 base) B.b) :
    E.pts (B.points x).val = compPt x B.incl :=
  E.pts.apply_symm_apply _

omit [NeZero N] in
theorem points_add (x y : SchemeHomOver (𝟙 base) B.b) :
    B.points (B.law.mul (𝟙 base) x y) = B.points x + B.points y := by
  apply Subtype.ext
  apply E.pts.injective
  change _ = E.pts ((B.points x).val + (B.points y).val)
  rw [E.add, B.points_apply, B.points_apply, B.points_apply, B.incl_add]

def realization (h : u.range = cmPoints Δ) : RealizesCM Δ B.law where
  points := B.points.trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro x; change x ∈ u.range ↔ x ∈ cmPoints Δ; rw [h]))
  one := by
    apply Subtype.ext
    apply E.pts.injective
    change E.pts (B.points (B.law.one _)).val = E.pts 0
    rw [B.points_apply, Respects.one B.incl_add, E.one]
  add := fun x y => Subtype.ext (congrArg (fun z : u.range => z.val) (B.points_add x y))

theorem dimension (h : u.range = cmPoints Δ) :
    SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) B.b := by
  let : Smooth B.b := B.abelian.smooth
  obtain ⟨g, hg⟩ := B.law.exists_smoothOfRelativeDimension_of_smooth
  rw [← geometric_dimension Δ B.law (B.realization h) B.comm B.abelian g]
  exact hg

end Factor

theorem geometric_factors (E : JacobianPoints Δ L) (H : E.HasGenerators) (A : CMOperator Δ) :
    ∃ (C : Factor E A.op) (_ : Factor E (complement A.scale A.op)),
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      ∀ z, E.pts.symm (compPt z C.incl) ∈ cmPoints Δ := by
  obtain ⟨h, k⟩ := E.both_algebraic H A
  obtain ⟨C⟩ := h.factor
  obtain ⟨D⟩ := k.factor
  exact ⟨C, D, C.dimension A.image_eq, fun z => by rw [← A.image_eq]; exact C.mem z⟩

#print axioms JacobianPoints.Algebraic.factor
#print axioms Factor.dimension
#print axioms geometric_factors

end
end Paper60.CMComparison
