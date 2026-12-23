import CMGraph
import Theorems.Thm_AlgebraicGeometry_isFinite_comp_of_isClosedImmersion_of_finite_setOf_exists_comp_eq
import Theorems.Thm_AlgebraicGeometry_surjective_of_forall_exists_comp_eq_of_isAlgClosed
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_of_surjective_of_isFinite_pullback_snd

/-! The addition map from the product of the two images is a finite, flat,
surjective group scheme morphism. -/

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

variable {X Y : Scheme.{0}} {f : X ⟶ base} {g : Y ⟶ base}
    {L : RelativeGroupLaw Qbar f} {M : RelativeGroupLaw Qbar g}

theorem isogeny_of_points (hX : AbelianSchemePropertyBundle Qbar f) (hcX : L.IsCommutative)
    (hY : AbelianSchemePropertyBundle Qbar g) (hcY : M.IsCommutative)
    (p : SchemeHomOver f g) (hp : Respects L M p)
    (hs : Function.Surjective (fun z : SchemeHomOver (𝟙 base) f => compPt z p))
    (hk : {z : SchemeHomOver (𝟙 base) f | compPt z p = M.one (𝟙 base)}.Finite) :
    IsFinite p.val ∧ Flat p.val ∧ Surjective p.val := by
  let : IsProper f := hX.proper
  let : IsProper g := hY.proper
  let : IsProper (p.1 ≫ g) := p.2.symm ▸ hX.proper
  let : IsProper p.1 := IsProper.of_comp p.1 g
  have surj : Surjective p.1 := by
    apply surjective_of_forall_exists_comp_eq_of_isAlgClosed p.1 g
    intro y hy
    obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
    exact ⟨x.1, congrArg Subtype.val hx⟩
  let e := M.one (𝟙 base)
  let : IsClosedImmersion e.1 := isClosedImmersion_of_comp_eq_id g e.1 e.2
  let i := pullback.fst p.1 e.1
  let t := pullback.snd p.1 e.1
  have hit : i ≫ f = t := by
    unfold i t
    refine (congrArg (pullback.fst p.1 e.1 ≫ ·) p.2.symm).trans ?_
    rw [← Category.assoc, pullback.condition, Category.assoc, e.2, Category.comp_id]
  have hfin : IsFinite t := by
    rw [← hit]
    apply isFinite_comp_of_isClosedImmersion_of_finite_setOf_exists_comp_eq Qbar f i
    apply hk.subset
    rintro z ⟨a, ha⟩
    have ht : a ≫ t = 𝟙 base := by rw [← hit, ← Category.assoc, ha, z.2]
    apply Subtype.ext
    change z.1 ≫ p.1 = e.1
    rw [← ha, Category.assoc, show i ≫ p.1 = t ≫ e.1 from pullback.condition,
      ← Category.assoc, ht, Category.id_comp]
  obtain ⟨h₁, h₂⟩ := L.isFinite_and_flat_of_surjective_of_isFinite_pullback_snd
    hcX hX M hcY hY p hp surj hfin
  exact ⟨h₁, h₂, surj⟩

namespace Factor

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} {E : JacobianPoints Δ L}
    {u w : AddMonoid.End (JH N Δ)} (C : Factor E u) (D : Factor E w)

def addition : SchemeHomOver (prodStr C.b D.b) f :=
  L.mul _ (compPt prodFst C.incl) (compPt prodSnd D.incl)

omit [NeZero N] in
theorem addition_hom : Respects (C.law.prod D.law) L (addition C D) := by
  have hp : Respects (C.law.prod D.law) C.law (prodFst (g := C.b) (h := D.b)) :=
    fun t x y => prodFst_hom C.law D.law t x y
  have hq : Respects (C.law.prod D.law) D.law (prodSnd (g := C.b) (h := D.b)) :=
    fun t x y => prodSnd_hom C.law D.law t x y
  intro T t x y
  exact Respects.prod (Respects.comp C.incl_add hp) (Respects.comp D.incl_add hq) E.comm t x y

def coordinates : SchemeHomOver (𝟙 base) (prodStr C.b D.b) ≃ u.range × w.range :=
  (prodPointEquiv _).trans (C.points.prodCongr D.points)

variable {A : CMOperator Δ} (B : Factor E A.op) (H : Factor E (complement A.scale A.op))

theorem addition_points (z : SchemeHomOver (𝟙 base) (prodStr B.b H.b)) :
    compPt z (addition B H) = E.pts (addImages A.scale A.op (coordinates B H z)) := by
  change _ = E.pts ((B.points (prodFstPt z)).val + (H.points (prodSndPt z)).val)
  rw [E.add, B.points_apply, H.points_apply]
  unfold addition
  have h : compPt z (L.mul _ (compPt prodFst B.incl) (compPt prodSnd H.incl)) =
      L.mul (𝟙 base) (compPt z (compPt prodFst B.incl)) (compPt z (compPt prodSnd H.incl)) :=
    L.mul_natural _ _ z.1 z.2 _ _
  rw [h, ← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc,
    schemeHomOverComp_prodFst, schemeHomOverComp_prodSnd]

theorem addition_isogeny :
    IsFinite (addition B H).val ∧ Flat (addition B H).val ∧ Surjective (addition B H).val := by
  apply isogeny_of_points (B.abelian.prodStr_commRing H.abelian) (RelativeGroupLaw.IsCommutative.prod B.comm H.comm)
    E.abelian E.comm _ (addition_hom B H)
  · intro y
    obtain ⟨x, rfl⟩ := E.pts.surjective y
    obtain ⟨a, rfl⟩ := A.sum_on_points.1 x
    obtain ⟨z, rfl⟩ := (coordinates B H).surjective a
    exact ⟨z, addition_points B H z⟩
  · have hk := A.sum_on_points.2
    have hf : (addImages A.scale A.op).ker.carrier.Finite := by
      apply Set.finite_coe_iff.mp
      exact hk
    apply (hf.preimage (coordinates B H).injective.injOn).subset
    intro z hz
    change compPt z (addition B H) = L.one _ at hz
    rw [addition_points, ← E.one] at hz
    exact E.pts.injective hz

end Factor

#print axioms Factor.addition_hom
#print axioms Factor.addition_isogeny

end
end Paper60.CMComparison
