import CMPicModel
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero
import Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_prodStr_commRing

/-! The two maps on the covering Jacobian parametrize the graph of the action on
geometric points. Its scheme image is an abelian subvariety of the product. -/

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

theorem Respects.of_inverse {a : SchemeHomOver f g} (ha : Respects L M a)
    [IsIso a.val] (b : SchemeHomOver g f) (e : b.val ≫ a.val = 𝟙 Y) :
    Respects M L b := by
  have act {T : Scheme.{0}} (t : T ⟶ base) (z : SchemeHomOver t g) :
      compPt (compPt z b) a = z := by
    apply Subtype.ext
    change (z.1 ≫ b.1) ≫ a.1 = z.1
    rw [Category.assoc, e, Category.comp_id]
  intro T t x y
  apply comp_inj a t
  dsimp only
  rw [ha, act, act, act]

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    (E : JacobianPoints Δ L) (u : AddMonoid.End (JH N Δ))

omit [NeZero N] in
theorem JacobianPoints.graph_image (hY : AbelianSchemePropertyBundle Qbar g)
    (a b : SchemeHomOver g f) (ha : Respects M L a) (hb : Respects M L b)
    (surj : ∀ x, ∃ y : SchemeHomOver (𝟙 base) g, compPt y a = E.pts x)
    (act : ∀ (y : SchemeHomOver (𝟙 base) g) x, compPt y a = E.pts x → compPt y b = E.pts (u x)) :
    ∃ (B : Scheme.{0}) (r : B ⟶ base) (P : RelativeGroupLaw Qbar r)
      (p q : SchemeHomOver r f), AbelianSchemePropertyBundle Qbar r ∧ P.IsCommutative ∧
        Respects P L p ∧ Respects P L q ∧
        Function.Bijective (fun z : SchemeHomOver (𝟙 base) r => compPt z p) ∧
        ∀ (z : SchemeHomOver (𝟙 base) r) x, compPt z p = E.pts x → compPt z q = E.pts (u x) := by
  let : Smooth g := hY.smooth
  let : IsProper g := hY.proper
  let : AlgebraicGeometry.IsReduced Y := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian g
  let : GeometricallyReduced g := GeometricallyReduced.of_isReduced_of_perfectField g
  let : ConnectedSpace Y := connected_abelian hY
  let σ := prodPairPt a b
  have hσ : Respects M (L.prod L) σ := fun t x y => prodPairPt_hom L L t M a b ha hb x y
  have hc : (L.prod L).IsCommutative := by
    intro T t x y
    rw [RelativeGroupLaw.prod_mul, RelativeGroupLaw.prod_mul, E.comm t (prodFstPt x),
      E.comm t (prodSndPt x)]
  obtain ⟨P, hB, hcomm, hcomp, hrange⟩ :=
    (L.prod L).exists_relativeGroupLaw_image_of_homomorphism
      (E.abelian.prodStr_commRing E.abelian) hc M σ hσ
  let r := σ.1.imageι ≫ prodStr f f
  let i : SchemeHomOver r (prodStr f f) := ⟨σ.1.imageι, rfl⟩
  let p : SchemeHomOver r f := compPt i prodFst
  let q : SchemeHomOver r f := compPt i prodSnd
  have hi : Respects P (L.prod L) i := hcomp
  have hp : Respects (L.prod L) L (prodFst (g := f) (h := f)) :=
    fun t x y => prodFst_hom L L t x y
  have hq : Respects (L.prod L) L (prodSnd (g := f) (h := f)) :=
    fun t x y => prodSnd_hom L L t x y
  have ran := hrange Qbar
  have ht : Spec.map (CommRingCat.ofHom (algebraMap Qbar Qbar)) = 𝟙 base := Spec.map_id _
  rw [ht] at ran
  have pair (z : SchemeHomOver (𝟙 base) r) (y : SchemeHomOver (𝟙 base) g)
      (h : compPt z i = compPt y σ) :
      compPt z p = compPt y a ∧ compPt z q = compPt y b := by
    unfold p q
    rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, h]
    unfold σ
    rw [schemeHomOverComp_prodPairPt, schemeHomOverComp_prodFst, schemeHomOverComp_prodSnd,
      prodFstPt_prodPairPt, prodSndPt_prodPairPt]
    exact ⟨rfl,rfl⟩
  have rel (z : SchemeHomOver (𝟙 base) r) (x) (hx : compPt z p = E.pts x) :
      compPt z q = E.pts (u x) := by
    obtain ⟨y, hy⟩ := (ran (compPt z i)).mp ⟨z, rfl⟩
    obtain ⟨e, e'⟩ := pair z y hy.symm
    exact e'.trans (act y x (e.symm.trans hx))
  refine ⟨_, r, P, p, q, hB, hcomm, hp.comp hi, hq.comp hi, ⟨?_, ?_⟩, rel⟩
  · intro z w e
    change compPt z p = compPt w p at e
    obtain ⟨x, hx⟩ := E.pts.surjective (compPt w p)
    have hq' := (rel z x (e.trans hx.symm)).trans (rel w x hx.symm).symm
    let : IsClosedImmersion i.val := inferInstanceAs (IsClosedImmersion σ.1.imageι)
    apply comp_inj i (𝟙 base)
    apply prodPt_ext
    · exact (schemeHomOverComp_assoc z i prodFst).trans
        (e.trans (schemeHomOverComp_assoc w i prodFst).symm)
    · exact (schemeHomOverComp_assoc z i prodSnd).trans
        (hq'.trans (schemeHomOverComp_assoc w i prodSnd).symm)
  · intro t
    obtain ⟨x, rfl⟩ := E.pts.surjective t
    obtain ⟨y, hy⟩ := surj x
    obtain ⟨z, hz⟩ := (ran (compPt y σ)).mpr ⟨y, rfl⟩
    exact ⟨z, (pair z y hz).1.trans hy⟩

#print axioms JacobianPoints.graph_image

omit [NeZero N] in
/-- In characteristic zero the graph projection is an isomorphism. -/
theorem JacobianPoints.algebraic_of_graph (hY : AbelianSchemePropertyBundle Qbar g)
    (a b : SchemeHomOver g f) (ha : Respects M L a) (hb : Respects M L b)
    (surj : ∀ x, ∃ y : SchemeHomOver (𝟙 base) g, compPt y a = E.pts x)
    (act : ∀ (y : SchemeHomOver (𝟙 base) g) x, compPt y a = E.pts x → compPt y b = E.pts (u x)) :
    E.Algebraic u := by
  obtain ⟨B, r, P, p, q, hB, hc, hp, hq, bij, rel⟩ :=
    E.graph_image u hY a b ha hb surj act
  let : Smooth f := E.abelian.smooth
  let : IsProper f := E.abelian.proper
  let : AlgebraicGeometry.IsReduced X := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian f
  let : IsProper (p.1 ≫ f) := p.2.symm ▸ hB.proper
  let : IsProper p.1 := IsProper.of_comp p.1 f
  let : IsIso p.1 :=
    P.isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero hc L p hp bij
  let i : SchemeHomOver f r := ⟨inv p.1, by rw [IsIso.inv_comp_eq, p.2]⟩
  have hi : Respects L P i := hp.of_inverse i (IsIso.inv_hom_id _)
  refine ⟨compPt i q, hq.comp hi, fun x => ?_⟩
  rw [← schemeHomOverComp_assoc]
  apply rel
  apply Subtype.ext
  change ((E.pts x).1 ≫ inv p.1) ≫ p.1 = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

#print axioms JacobianPoints.algebraic_of_graph

end
end Paper60.CMComparison
