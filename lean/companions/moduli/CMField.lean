import CheckGoodModels
import Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_of_field
import CMAlgebraic
import Theorems.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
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

open CategoryTheory.Limits
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

/-! Finite definition of an individual geometric morphism, keeping the points of the
Fourier model and their actual coefficient action. -/

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

/-- The descent property needed for all geometric homomorphisms, with no prescribed
number field of definition. -/
def OpenAction {J : Scheme.{0}} {g : J ⟶ base} {L : RelativeGroupLaw Qbar g}
    (E : JacobianPoints Δ L) : Prop :=
  ∀ (v : AddMonoid.End (JH N Δ)), E.Algebraic v →
    ∃ D : Subgroup Gal, IsOpen (D : Set Gal) ∧
      ∀ s : D, ∀ x, v ((s : Gal) • x) = (s : Gal) • v x

variable {R : Type} [CommRing R] [Algebra R Qbar]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)}

theorem fixes_fg (fixed : ∀ (s : Gal) (r : R), s (algebraMap R Qbar r) = algebraMap R Qbar r)
    (T : Subalgebra R Qbar) (hT : T.FG) :
    ∃ D : Subgroup Gal, IsOpen (D : Set Gal) ∧ ∀ s : D, ∀ x : T, (s : Gal) x.val = x.val := by
  obtain ⟨S, rfl⟩ := hT
  let K := IntermediateField.adjoin ℚ (↑S : Set Qbar)
  let : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun s x => ?_⟩
  have hh := (IntermediateField.mem_fixingSubgroup_iff K s.val).mp s.property
  exact Algebra.adjoin_induction (p := fun y _ => s.val y = y)
    (fun y hy => hh y (IntermediateField.subset_adjoin ℚ _ hy)) (fixed s)
    (fun _ _ _ _ a b => by rw [map_add, a, b])
    (fun _ _ _ _ a b => by rw [map_mul, a, b]) x.property

local notation "ι" => Spec.map (CommRingCat.ofHom (algebraMap R Qbar))
local notation "g" => pullback.snd f ι
local notation "pr" => pullback.fst f ι
local notation "sp(" s ")" => Spec.map (CommRingCat.ofHom ((s : Gal) : Qbar →+* Qbar))

omit [NeZero N] in
/-- The descended map need not preserve the group law for this argument. -/
theorem open_of_pullback [QuasiCompact f] [QuasiSeparated f] [LocallyOfFinitePresentation f]
    (fixed : ∀ (s : Gal) (r : R), s (algebraMap R Qbar r) = algebraMap R Qbar r)
    {L : RelativeGroupLaw Qbar g} (E : JacobianPoints Δ L)
    (hgal : ∀ (s : Gal) (x : JH N Δ), (E.pts (s • x)).1 ≫ pr = sp(s) ≫ (E.pts x).1 ≫ pr) :
    OpenAction E := by
  intro v hv
  obtain ⟨a, _, ha⟩ := hv
  obtain ⟨T, ht, _, a₀, _, desc⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      (A₀ := R) (A := Qbar) (X₁ := fun _ : Unit => J) (X₂ := fun _ : Unit => J)
      (fun _ => f) (fun _ => f) (fun _ => a.val) (fun _ => a.property) ∅
  obtain ⟨D, hd, fix⟩ := fixes_fg fixed T ht
  let j := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let p := Spec.map (CommRingCat.ofHom T.val.toRingHom)
  have pj : p ≫ j = ι := by
    rw [show p ≫ j = Spec.map (CommRingCat.ofHom (algebraMap R T) ≫
      CommRingCat.ofHom T.val.toRingHom) from (Spec.map_comp _ _).symm]
    rfl
  let q : pullback f ι ⟶ pullback f j :=
    pullback.lift pr (g ≫ p) (by rw [Category.assoc, pj, pullback.condition])
  have qf : q ≫ pullback.fst f j = pr := pullback.lift_fst _ _ _
  have qs : q ≫ pullback.snd f j = g ≫ p := pullback.lift_snd _ _ _
  have square : q ≫ a₀ () = a.1 ≫ q := desc () q q qf qs qf qs
  refine ⟨D, hd, fun s x => ?_⟩
  have sp_fix : sp(s) ≫ p = p := by
    have e : ((s.val : Gal) : Qbar →+* Qbar).comp T.val.toRingHom = T.val.toRingHom :=
      RingHom.ext (fix s)
    unfold p
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]
  have comm (z : JH N Δ) : (E.pts (s.val • z)).1 ≫ q = sp(s) ≫ (E.pts z).1 ≫ q := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, qf, hgal]
    · rw [Category.assoc, Category.assoc, Category.assoc, qs, ← Category.assoc (E.pts _).1,
        (E.pts _).property, Category.id_comp, ← Category.assoc (E.pts _).1,
        (E.pts _).property, Category.id_comp, sp_fix]
  have map (z : JH N Δ) : (E.pts (v z)).1 ≫ q = (E.pts z).1 ≫ q ≫ a₀ () := by
    rw [← ha, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, square]
  have h : (E.pts (v (s.val • x))).1 ≫ q = (E.pts (s.val • v x)).1 ≫ q := by
    rw [map, comm, map, ← Category.assoc, comm, Category.assoc, Category.assoc]
  apply E.pts.injective
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [← qf, ← Category.assoc, h, Category.assoc]
  · exact (E.pts _).2.trans (E.pts _).2.symm

#print axioms open_of_pullback

open RelativeGroupLaw

variable (L₀ : RelativeGroupLaw R f)
    (hB : AbelianSchemePropertyBundle R f) (hc : L₀.IsCommutative)
    (e : JH N Δ ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Qbar))) f)
    (ha : ∀ x y, e (x + y) = L₀.mul (Spec.map (CommRingCat.ofHom (algebraMap R Qbar))) (e x) (e y))

def liftEquiv : SchemeHomOver ι f ≃ SchemeHomOver (𝟙 base) g where
  toFun x := ⟨pullback.lift x.1 (𝟙 base) (by rw [Category.id_comp, x.2]), pullback.lift_snd _ _ _⟩
  invFun z := ⟨z.1 ≫ pr, by rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, Category.id_comp]⟩
  left_inv x := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv z := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans z.2.symm))

theorem liftEquiv_fst (x : SchemeHomOver ι f) :
    (liftEquiv x).1 ≫ pr = x.1 := pullback.lift_fst _ _ _

omit [NeZero N] in
theorem liftEquiv_mul (x y : SchemeHomOver ι f) :
    liftEquiv (L₀.mul ι x y) = (L₀.baseChange ι).mul (𝟙 base) (liftEquiv x) (liftEquiv y) := by
  apply (baseChangePointEquiv ι (𝟙 base)).injective
  change baseChangePointToBase ι _ = baseChangePointToBase ι _
  rw [baseChangePointToBase_mul]
  have proj (z : SchemeHomOver ι f) :
      baseChangePointToBase ι (liftEquiv z) =
        GoodReductionJacobian.schemeHomOverComp (𝟙 base) rfl z :=
    Subtype.ext ((liftEquiv_fst z).trans (Category.id_comp z.1).symm)
  rw [proj, proj, proj, L₀.mul_natural]

def onGeneric : JacobianPoints Δ (L₀.baseChange ι) where
  abelian := hB.baseChange_of_field ι
  comm := by
    intro T t x y
    rw [baseChange_mul, baseChange_mul, hc]
  pts := e.trans liftEquiv
  add := by
    intro x y
    change liftEquiv (e (x + y)) = _
    rw [ha, liftEquiv_mul]
    rfl

omit [NeZero N] in
theorem open_onGeneric
    (fixed : ∀ (s : Gal) (r : R), s (algebraMap R Qbar r) = algebraMap R Qbar r)
    (hgal : ∀ (s : Gal) (x : JH N Δ), (e (s • x)).1 = sp(s) ≫ (e x).1) :
    OpenAction (onGeneric L₀ hB hc e ha) := by
  let : Smooth f := hB.smooth
  let : IsProper f := hB.proper
  refine open_of_pullback fixed _ (fun s x => ?_)
  change (liftEquiv (e _)).1 ≫ pr = sp(s) ≫ (liftEquiv (e _)).1 ≫ pr
  rw [liftEquiv_fst, liftEquiv_fst, hgal]

variable {ℓ : ℕ} [Fact ℓ.Prime] (M : GoodReduction.Models N Δ ℓ)

/-- The base-changed Jacobian of the Fourier curve from the good reduction companion. -/
def fourierPoints :
    JacobianPoints Δ (M.jac.law.baseChange (GoodReduction.generic ℓ)) :=
  onGeneric M.jac.law M.jac.abelian M.jac.comm M.jac.pts M.jac.add

omit [NeZero N] in
theorem fourier_open : OpenAction (fourierPoints M) := by
  refine open_onGeneric M.jac.law M.jac.abelian M.jac.comm M.jac.pts M.jac.add ?_ M.jac.galois
  intro s r
  exact s.commutes r.val

#print axioms fourier_open

end
end Paper60.CMComparison
