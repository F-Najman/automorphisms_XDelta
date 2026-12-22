import S3FixedExt
import CMGeometric
import Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker

/-! # Restriction to a geometric factor in Proposition 3.2

An ambient endomorphism that preserves the subgroup of geometric points
restricts to an actual endomorphism of the abelian subvariety. Closed points
are dense in the source, and schematically factoring the map uses that the
source is reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Fixed

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.CMComparison
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "compPt" => NeronModelInfra.schemeHomOverComp

section Closed
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "base" => Spec (CommRingCat.of K)

/-- A morphism from a reduced scheme locally of finite type over an algebraically
closed field factors through a closed immersion when all of its geometric
points do. The factorization is unique. -/
theorem lift_closed {X B Y : Scheme.{0}} {f : X ⟶ base} {b : B ⟶ base} {g : Y ⟶ base}
    [AlgebraicGeometry.IsReduced Y] [LocallyOfFiniteType g]
    (i : SchemeHomOver b f) [IsClosedImmersion i.1] (a : SchemeHomOver g f)
    (h : ∀ x : SchemeHomOver (𝟙 base) g,
      ∃ y : SchemeHomOver (𝟙 base) b, compPt y i = compPt x a) :
    ∃! c : SchemeHomOver g b, compPt c i = a := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have hz : IsClosed (Set.range i.1) := i.1.isClosedEmbedding.isClosed_range
  have hc : closedPoints Y ⊆ a.1 ⁻¹' Set.range i.1 := by
    intro x hx
    obtain ⟨z, he⟩ := (pointEquivClosedPoint g).surjective ⟨x, hx⟩
    have e : z.1 (IsLocalRing.closedPoint K) = x := congrArg Subtype.val he
    obtain ⟨y, hy⟩ := h z
    rw [← e]
    exact ⟨y.1 (IsLocalRing.closedPoint K),
      congrArg (fun t : SchemeHomOver (𝟙 base) f => t.1 (IsLocalRing.closedPoint K)) hy⟩
  have hsub : Set.range a.1 ⊆ Set.range i.1 := by
    have h' := closure_minimal hc (hz.preimage a.1.continuous)
    rw [closure_closedPoints] at h'
    rintro _ ⟨x,rfl⟩
    exact h' (Set.mem_univ x)
  have hle : i.1.ker ≤ a.1.ker := by
    let Z : TopologicalSpace.Closeds X := ⟨Set.range i.1, hz⟩
    have hs : i.1.ker.support = Z := by
      ext1
      rw [Scheme.Hom.support_ker]
      exact hz.closure_eq
    refine le_trans ?_
      ((Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker Z).2 a.1 hsub)
    rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.le_radical _
  let c := IsClosedImmersion.lift i.1 a.1 hle
  have he : c ≫ i.1 = a.1 := IsClosedImmersion.lift_fac i.1 a.1 hle
  have hb : c ≫ b = g := by
    rw [← i.2, ← Category.assoc, he, a.2]
  refine ⟨⟨c, hb⟩, Subtype.ext he, fun z hz => ?_⟩
  apply Subtype.ext
  exact (cancel_mono i.val).mp ((congrArg Subtype.val hz).trans he.symm)

end Closed

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
variable {X Y : Scheme.{0}} {f : X ⟶ base} {g : Y ⟶ base}
    {L : RelativeGroupLaw Qbar f} {M : RelativeGroupLaw Qbar g}
    {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {E : JacobianPoints Δ L} {w : AddMonoid.End (JH N Δ)} (D : Factor E w)

omit [NeZero N] in
theorem factor_lift [AlgebraicGeometry.IsReduced Y] [LocallyOfFiniteType g]
    (a : SchemeHomOver g f) (h : ∀ x : SchemeHomOver (𝟙 base) g,
      E.pts.symm (compPt x a) ∈ w.range) :
    ∃! c : SchemeHomOver g D.b, compPt c D.incl = a := by
  let : IsClosedImmersion D.incl.1 := D.closed
  apply lift_closed D.incl a
  intro x
  obtain ⟨y, hy⟩ := D.points.surjective ⟨_, h x⟩
  refine ⟨y, ?_⟩
  rw [← D.points_apply, hy]
  exact E.pts.apply_symm_apply _

omit [NeZero N] in
theorem factor_hom {a : SchemeHomOver g f} (ha : Respects M L a)
    {c : SchemeHomOver g D.b} (he : compPt c D.incl = a) : Respects M D.law c := by
  let : IsClosedImmersion D.incl.1 := D.closed
  intro T t x y
  apply comp_inj D.incl t
  change compPt (compPt _ c) D.incl = compPt (D.law.mul t _ _) D.incl
  rw [D.incl_add, schemeHomOverComp_assoc, schemeHomOverComp_assoc, schemeHomOverComp_assoc,
    he, ha]

omit [NeZero N] in
/-- Restrict any endomorphism of the Jacobian to a stable factor. Its action
on the subgroup of divisor classes is exactly the original action. -/
theorem restrict_hom (a : SchemeHomOver f f) (ha : Respects L L a)
    (u : AddMonoid.End (JH N Δ)) (hu : ∀ x, compPt (E.pts x) a = E.pts (u x))
    (hstable : ∀ x ∈ w.range, u x ∈ w.range) :
    ∃! b : SchemeHomOver D.b D.b, Respects D.law D.law b ∧
      compPt b D.incl = compPt D.incl a ∧
      ∀ x : SchemeHomOver (𝟙 base) D.b, (D.points (compPt x b)).val = u (D.points x).val := by
  let : Smooth D.b := D.abelian.smooth
  let : AlgebraicGeometry.IsReduced D.B := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian D.b
  have hs (x : SchemeHomOver (𝟙 base) D.b) :
      E.pts.symm (compPt x (compPt D.incl a)) ∈ w.range := by
    rw [← schemeHomOverComp_assoc, ← D.points_apply, hu, E.pts.symm_apply_apply]
    exact hstable _ (D.points x).property
  obtain ⟨b, hb, hun⟩ := factor_lift D (compPt D.incl a) hs
  refine ⟨b, ⟨factor_hom D (ha.comp D.incl_add) hb, hb, ?_⟩, fun c hc => hun c hc.2.1⟩
  intro x
  apply E.pts.injective
  rw [D.points_apply, schemeHomOverComp_assoc, hb, ← schemeHomOverComp_assoc,
    ← D.points_apply, hu]

omit [NeZero N] in
/-- The restriction equation on schemes is equivalent to equality on the
subgroup of geometric points. The factors need not be stable under either map. -/
theorem restriction_iff (a b : SchemeHomOver f f) (u v : AddMonoid.End (JH N Δ))
    (hu : ∀ x, compPt (E.pts x) a = E.pts (u x))
    (hv : ∀ x, compPt (E.pts x) b = E.pts (v x)) :
    D.incl.1 ≫ a.1 = D.incl.1 ≫ b.1 ↔ ∀ x ∈ w.range, u x = v x := by
  let : Smooth D.b := D.abelian.smooth
  let : IsProper f := E.abelian.proper
  let : AlgebraicGeometry.IsReduced D.B := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian D.b
  have eq (z : SchemeHomOver (𝟙 base) D.b) :
      z.1 ≫ D.incl.1 ≫ a.1 = z.1 ≫ D.incl.1 ≫ b.1 ↔ u (D.points z).val = v (D.points z).val := by
    rw [← Category.assoc, ← Category.assoc]
    change (compPt (compPt z D.incl) a).1 = (compPt (compPt z D.incl) b).1 ↔ _
    rw [← D.points_apply, hu, hv, Subtype.val_inj, E.pts.injective.eq_iff]
  constructor
  · intro h x hx
    obtain ⟨z, hz⟩ := D.points.surjective ⟨x, hx⟩
    have he := (eq z).mp (by rw [h])
    rwa [hz] at he
  · intro h
    apply hom_ext (p := D.b) (q := f)
      (by rw [Category.assoc, a.2, D.incl.2]) (by rw [Category.assoc, b.2, D.incl.2])
    exact fun z => (eq z).mpr (h _ (D.points z).property)

#print axioms lift_closed
#print axioms factor_lift
#print axioms factor_hom
#print axioms restrict_hom
#print axioms restriction_iff

end
end Paper60.Fixed
