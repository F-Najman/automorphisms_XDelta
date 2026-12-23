import CheckGoodReduction
import Theorems.Thm_ModularCurve_exists_abelianSchemePropertyBundle_model_jH
import Theorems.Thm_ModularCurve_exists_smoothProperModel_qExpFunctionField_genericFibre_galoisCompat_of_not_dvd

/-!
# Good reduction of the Fourier curve and its Jacobian, §8

Keep the two-chart curve over ℤ_(ℓ) fixed. Both geometric fibres, the cusp
section, the Abel–Jacobi map, and the points of the abelian scheme refer to
this one curve. The two specializations are FLT's actual maps on places and
on divisor classes. Extending an automorphism of the generic fibre to the
integral curve is a separate problem.
-/

noncomputable section

namespace Paper60.OggPort.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open ModularCurve GoodReductionJacobian IsLocalRing
open NeronModelInfra hiding schemeHomOverComp
open P2MW.S_ModularCurve_exists_abelianSchemePropertyBundle_model_jH.ModularCurve.JHModelGlue

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 800000

local notation "Qbar" => AlgebraicClosure ℚ
local notation "sp(" i ")" => Spec.map (CommRingCat.ofHom (i))

section Fibres

variable {B X : Scheme.{0}} (c : X ⟶ B) {K : Type} [Field K]
  (i : Spec (CommRingCat.of K) ⟶ B) (F : Type) [Field F] [Algebra K F]

/-- A curve with the indicated function field identified with a geometric fibre. -/
structure Fibre where
  model : CurveModel K F
  e : model.C ⟶ pullback c i
  iso : IsIso e
  overBase : e ≫ pullback.snd c i = model.toBase

namespace Fibre

variable {c i F} (D : Fibre c i F)

/-- Coordinates on the fibre viewed as points of the total space. -/
def coordinates :
    {x : Spec (CommRingCat.of K) ⟶ D.model.C // x ≫ D.model.toBase = 𝟙 _} ≃
      SchemeHomOver i c := by
  haveI := D.iso
  have hi : inv D.e ≫ D.model.toBase = pullback.snd c i := by
    rw [IsIso.inv_comp_eq, D.overBase]
  refine {
    toFun := fun x => ⟨x.1 ≫ D.e ≫ pullback.fst c i, by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc D.e,
        D.overBase, ← Category.assoc, x.2, Category.id_comp]⟩
    invFun := fun y => ⟨pullback.lift y.1 (𝟙 _) (by rw [y.2, Category.id_comp]) ≫ inv D.e, by
      rw [Category.assoc, hi, pullback.lift_snd]⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Subtype.ext
    dsimp only
    rw [← cancel_mono D.e, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, D.overBase, x.2]
  · intro y
    apply Subtype.ext
    dsimp only
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

/-- Places of the function field as geometric points on the integral model. -/
def points [IsAlgClosed K] : Place K F ≃ SchemeHomOver i c :=
  D.model.pointEquivPlace.symm.trans D.coordinates

end Fibre

variable {c i F} [IsAlgClosed K]
variable {J : Scheme.{0}} {f : J ⟶ B}

/-- Normalization of the Abel–Jacobi map on a fibre at the given section. -/
def Normalized (ε : SchemeHomOver (𝟙 B) c) (aj : SchemeHomOver c f)
    (D : Fibre c i F) (pts : Pic0 K F ≃ SchemeHomOver i f) : Prop :=
  ∀ (x s : {q : Spec (CommRingCat.of K) ⟶ D.model.C // q ≫ D.model.toBase = 𝟙 _}),
    s.1 ≫ D.e ≫ pullback.fst c i = i ≫ ε.1 →
    ∃ d : Divisor.degZero (K := K) (F := F),
      (d : Divisor K F) = Finsupp.single (D.model.pointEquivPlace x) 1 -
        Finsupp.single (D.model.pointEquivPlace s) 1 ∧
      (pts (Pic0.mk d)).1 = x.1 ≫ D.e ≫ pullback.fst c i ≫ aj.1

end Fibres

section LocalModel

variable (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]

abbrev R := ↥(GaloisRep.ratLocalizedAt ℓ)

def j : ↥(xHFunctionField M H) :=
  ⟨jqModC ℚ, intFormRatiosC_subset ℚ _ (jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H))⟩

instance : Fact (j M H ≠ 0) := ⟨fun h => jq_ne_zero (by
  have he := congrArg Subtype.val h
  simpa [j, jqModC_rat] using he)⟩

abbrev X := TwoChartIntegralModel (R ℓ) ↥(xHFunctionField M H) (j M H)
abbrev c : X M H ℓ ⟶ Spec (CommRingCat.of (R ℓ)) :=
  TwoChartIntegralModel.toBase _ _ (j M H)
abbrev generic := sp(algebraMap (R ℓ) Qbar)

abbrev GenericFibre := Fibre (c M H ℓ) (generic ℓ) ↥(xHFunctionFieldBar M H)

abbrev ChartInf := ↥(TwoChartIntegralModel.chartAlgInf (R ℓ) ↥(xHFunctionField M H) (j M H))

/-- The section obtained by taking the constant coefficient in the infinity chart. -/
structure Cusp where
  eval : ChartInf M H ℓ →ₐ[R ℓ] R ℓ
  regular : ∀ b : ChartInf M H ℓ,
    (∀ n : ℤ, n < 0 → ((b : ↥(xHFunctionField M H)) : LaurentSeries ℚ).coeff n = 0) ∧
      ((eval b : R ℓ) : ℚ) = ((b : ↥(xHFunctionField M H)) : LaurentSeries ℚ).coeff 0

def Cusp.sectionMap {M H ℓ} [Fact ℓ.Prime] (s : Cusp M H ℓ) :
    SchemeHomOver (𝟙 _) (c M H ℓ) := sectionOfRetraction _ _ _ s.eval

/-- Abel–Jacobi data on the explicit curve, including the generic fibre. -/
structure Jacobian (s : Cusp M H ℓ) (η : GenericFibre M H ℓ) where
  J : Scheme.{0}
  f : J ⟶ Spec (CommRingCat.of (R ℓ))
  law : RelativeGroupLaw (R ℓ) f
  abelian : AbelianSchemePropertyBundle (R ℓ) f
  comm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (R ℓ))) (x y : SchemeHomOver t f),
    law.mul t x y = law.mul t y x
  aj : SchemeHomOver (c M H ℓ) f
  cusp_zero : s.sectionMap.1 ≫ aj.1 = (law.one (𝟙 _)).1
  pts : JH M H ≃ SchemeHomOver (generic ℓ) f
  add : ∀ x y, pts (x + y) = law.mul _ (pts x) (pts y)
  norm : Normalized s.sectionMap aj η pts
  galois : ∀ (σ : Qbar ≃ₐ[ℚ] Qbar) (x : JH M H),
    (pts (σ • x)).1 = sp((σ : Qbar →+* Qbar)) ≫ (pts x).1

variable (A : ValuationSubring Qbar)

abbrev SpecialFibre (ρ : R ℓ →+* ↥A) :=
  Fibre (c M H ℓ) sp((residue ↥A).comp ρ) ↥(xHFunctionFieldC (ResidueField ↥A) M H)

attribute [local instance] ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat

/-- The special fibre of the same model and the specialization of its Jacobian.
Both restrictions of points are over the same map from the valuation ring. -/
structure Specialization (s : Cusp M H ℓ) (η : GenericFibre M H ℓ)
    (B : Jacobian M H ℓ s η) where
  ρ : R ℓ →+* ↥A
  overBase : A.subtype.comp ρ = algebraMap (R ℓ) Qbar
  fibre : SpecialFibre M H ℓ A ρ
  inputs : ReductionInputsQExpModL A (CohCarrier.GammaH M H)
  reduce : ∀ (xA : SchemeHomOver sp(ρ) (c M H ℓ)) (P Q),
    (η.points P).1 = sp(A.subtype) ≫ xA.1 →
    (fibre.points Q).1 = sp(residue ↥A) ≫ xA.1 →
    Q = placeReductionQExpModL inputs P
  pts : JHC M H (ResidueField ↥A) ≃ SchemeHomOver sp((residue ↥A).comp ρ) B.f
  add : ∀ x y, pts (x + y) = B.law.mul _ (pts x) (pts y)
  norm : Normalized s.sectionMap B.aj fibre pts
  lift : ∀ z : JH M H, ∃ zA : SchemeHomOver sp(ρ) B.f,
    sp(A.subtype) ≫ zA.1 = (B.pts z).1 ∧
    sp(residue ↥A) ≫ zA.1 = (pts (reductionQExpModL A (CohCarrier.GammaH M H) z)).1

/-- A single proper smooth curve and abelian scheme for all places over ℓ. -/
structure Models where
  proper : IsProper (c M H ℓ)
  smooth : SmoothOfRelativeDimension 1 (c M H ℓ)
  integral : GeometricallyIntegral (c M H ℓ)
  cover : (X M H ℓ).TwoAffineOpenCover
  fin : cover.U0 = TwoChartIntegralModel.chartFinOpen (R ℓ) ↥(xHFunctionField M H) (j M H)
  inf : cover.U1 = TwoChartIntegralModel.chartInfOpen (R ℓ) ↥(xHFunctionField M H) (j M H)
  cusp : Cusp M H ℓ
  η : GenericFibre M H ℓ
  galois : ∀ (σ : Qbar ≃ₐ[ℚ] Qbar) (P P'),
    (η.points P').1 = sp((σ : Qbar →+* Qbar)) ≫ (η.points P).1 →
    P' = arithmeticGalois (L := Qbar) (xHFunctionField M H) σ • P
  jac : Jacobian M H ℓ cusp η
  specialize : ∀ A : ValuationSubring Qbar, A.LiesOverPrime ℓ →
    Specialization M H ℓ A cusp η jac

end LocalModel

section Construction

attribute [local instance] ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat

private def changeBase {B T J : Scheme.{0}} {i i' : T ⟶ B} {f : J ⟶ B}
    (hi : i = i') : SchemeHomOver i f ≃ SchemeHomOver i' f :=
  ⟨fun x => ⟨x.1, x.2.trans hi⟩, fun x => ⟨x.1, x.2.trans hi.symm⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem changeBase_eq {B T J : Scheme.{0}} {i i' : T ⟶ B} {f : J ⟶ B}
    (hi : i = i') (x : SchemeHomOver i f) :
    changeBase hi x = schemeHomOverComp (𝟙 _) ((Category.id_comp _).trans hi) x :=
  Subtype.ext (Category.id_comp _).symm

/-- At every prime away from the level the two geometric fibres of the explicit
curve and the two point groups of its relative Jacobian specialize compatibly.
No congruence on the prime or choice of a particular valuation is needed. -/
theorem models_nonempty (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) : Nonempty (Models M H ℓ) := by
  classical
  let Γ := CohCarrier.GammaH M H
  have hΓ := Gamma1_le_GammaH M H
  have hΓ' := CohCarrier.GammaH_le_Gamma0 H
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have hT := translation_mem_GammaH M H
  let jΓ : ↥(qExpFunctionFieldC ℚ Γ) := j M H
  have hj : Fact (jΓ ≠ 0) :=
    (inferInstance : Fact (j M H ≠ 0))
  obtain ⟨hp, hs, hg⟩ :=
    isProper_and_smooth_and_geometricallyIntegral_twoChartIntegralModel_qExpFunctionFieldC_of_not_dvd
      M Γ hΓ hΓ' ℓ hℓM jΓ rfl
  let cΓ := TwoChartIntegralModel.toBase (R ℓ) ↥(qExpFunctionFieldC ℚ Γ) jΓ
  have : IsProper cΓ := hp
  have : SmoothOfRelativeDimension 1 cΓ := hs
  have : GeometricallyIntegral cΓ := hg
  have : IsProper (c M H ℓ) := hp
  have : SmoothOfRelativeDimension 1 (c M H ℓ) := hs
  have : GeometricallyIntegral (c M H ℓ) := hg
  obtain ⟨V, hfin, hinf⟩ := TwoChartIntegralModel.exists_twoAffineOpenCover_U0_eq_chartFinOpen
    (R ℓ) ↥(xHFunctionField M H) (j M H)
  obtain ⟨ev, hev⟩ := exists_algHom_chartAlgInf_ratLocalizedAt_apply_eq_coeff_zero
    (xHFunctionField M H) ℓ (j M H) coeff_jqModC_inv_of_nonpos
  let s : Cusp M H ℓ := ⟨ev, hev⟩
  have : IsDiscreteValuationRing (R ℓ) :=
    GaloisRep.isDiscreteValuationRing_ratLocalizedAt ℓ Fact.out
  have hmaps : ∀ m : ℕ, ∃ d : SmoothProperCurve.FiniteMapData cΓ s.sectionMap,
      m ≤ d.m ∧ d.LevelSetsGenericallyEtale := by
    intro m
    obtain ⟨d, hm, hu⟩ := SmoothProperCurve.exists_finiteMapData_le_isUnit_of_twoAffineOpenCover
      (R ℓ) cΓ s.sectionMap V m
    exact ⟨d, hm, SmoothProperCurve.exists_polynomial_isUnit_aeval_imp_etale_levelSet
      (R ℓ) cΓ s.sectionMap d.U d.isAffineOpen_U d.mem_U_iff d.f d.m hu d.levelSet_free⟩
  obtain ⟨J, f, L, aj, hB, hcomm, hzero, hpts⟩ :=
    exists_relJacobian_of_smoothOfRelativeDimension_one_of_finiteMapData.{0,0}
      (R ℓ) cΓ s.sectionMap hmaps
  obtain ⟨Cη, eη, hiso, hbase, hgal, ρ, hρ, Cs, es, hisos, hbases, hred⟩ :=
    exists_fibreCurveModels_twoChartIntegralModel_qExpFunctionFieldC_isPlaceReductionQExpModL_of_not_dvd
      M Γ hΓ hΓ' ℓ hℓM jΓ rfl
  let η : GenericFibre M H ℓ := ⟨Cη, eη, hiso, hbase⟩
  have : IsCurveOver Qbar (FBar (qExpFunctionFieldC ℚ Γ)) := by
    obtain ⟨x, hx, hfd⟩ :=
      JOneES.exists_transcendental_finiteDimensional_laurentBaseChange Qbar Γ hT
    exact isCurveOver_of_transcendental_of_perfectField hx hfd
  obtain ⟨pts, hadd, hnorm⟩ :=
    hpts Qbar (algebraMap (R ℓ) Qbar) (FBar (qExpFunctionFieldC ℚ Γ)) Cη eη hbase
  let B : Jacobian M H ℓ s η :=
    ⟨J, f, L, hB, fun t x y => hcomm t x y, aj, hzero, pts, hadd, hnorm,
      galois_pts_of_abelJacobi_normalised (qExpFunctionFieldC ℚ Γ) ℓ cΓ s.sectionMap
        Cη eη hbase hgal L aj pts hadd hnorm⟩
  refine ⟨hp, hs, hg, V, hfin, hinf, s, η, ?_, B, ?_⟩
  · intro σ P P' heq
    have hh := hgal σ (Cη.pointEquivPlace.symm P) (Cη.pointEquivPlace.symm P') heq
    exact (Cη.pointEquivPlace.apply_symm_apply P').symm.trans (hh.trans
      (congrArg (fun v => arithmeticGalois (L := Qbar) (qExpFunctionFieldC ℚ Γ) σ • v)
        (Cη.pointEquivPlace.apply_symm_apply P)))
  · intro A hA
    apply Classical.choice
    obtain ⟨⟨x, hx, hfd⟩, hinp⟩ :=
      exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd M H hℓM A hA
    have : IsCurveOver (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) Γ) :=
      isCurveOver_of_transcendental_of_perfectField hx hfd
    have := hisos A hA
    obtain ⟨ptsκ, haddκ, hnormκ⟩ := hpts (ResidueField ↥A) ((residue ↥A).comp (ρ A hA))
      ↥(qExpFunctionFieldC (ResidueField ↥A) Γ) (Cs A hA) (es A hA) (hbases A hA)
    obtain ⟨r, hr, hpt⟩ := hred A hA
    have hrr := r_eq_placeReductionQExpModL Γ hT A r hr hinp
    refine ⟨ρ A hA, hρ A hA, ⟨Cs A hA, es A hA, hisos A hA, hbases A hA⟩, hinp,
      ?_, ptsκ, haddκ, hnormκ, ?_⟩
    · intro xA P Q hx hy
      have hh := hpt xA (Cη.pointEquivPlace.symm P)
        ((Cs A hA).pointEquivPlace.symm Q) hx hy
      exact ((Cs A hA).pointEquivPlace.apply_symm_apply Q).symm.trans
        (hh.trans ((congrArg r (Cη.pointEquivPlace.apply_symm_apply P)).trans (congrFun hrr P)))
    · have hη : generic ℓ = sp(A.subtype) ≫ sp(ρ A hA) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ A hA]
      have hκ : sp((residue ↥A).comp (ρ A hA)) = sp(residue ↥A) ≫ sp(ρ A hA) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      intro z
      obtain ⟨zA, hzη, hzκ⟩ := sp_agreement Γ ℓ cΓ s.sectionMap Cη eη hbase
        A (ρ A hA) (hρ A hA) (Cs A hA) (es A hA) (hbases A hA) r hpt hinp
        L aj pts hadd hnorm ptsκ haddκ hnormκ
        (pts.trans (changeBase hη)) (fun x => changeBase_eq hη (pts x))
        (ptsκ.trans (changeBase hκ)) (fun x => changeBase_eq hκ (ptsκ x)) hrr z
      exact ⟨zA, congrArg Subtype.val hzη, congrArg Subtype.val hzκ⟩

#print axioms models_nonempty

end Construction

section Lifting

variable {M ℓ : ℕ} {H : Subgroup (ZMod M)ˣ} [Fact ℓ.Prime]
  {A : ValuationSubring Qbar}

omit [Fact ℓ.Prime] in
/-- The valuative criterion for this base and a chosen place over it. -/
theorem unique_extension {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of (R ℓ))}
    (hp : IsProper p) (ρ : R ℓ →+* ↥A) (hρ : A.subtype.comp ρ = algebraMap (R ℓ) Qbar)
    (x : SchemeHomOver (generic ℓ) p) :
    ∃! a : SchemeHomOver sp(ρ) p, sp(A.subtype) ≫ a.1 = x.1 := by
  have sq : CommSq x.1 sp((algebraMap ↥A Qbar)) p sp(ρ) := ⟨by
    rw [x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun i : R ℓ →+* Qbar => sp(i)) hρ.symm⟩
  have hc : ValuativeCriterion p :=
    (show (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) p
      from IsProper.eq_valuativeCriterion ▸ hp).1.1.1
  obtain ⟨u⟩ := hc (ValuativeCommSq.mk ↥A Qbar x.1 sp(ρ) sq)
  refine ⟨⟨u.default.l, u.default.fac_right⟩, u.default.fac_left, ?_⟩
  intro b hb
  exact Subtype.ext (congrArg (fun l : sq.LiftStruct => l.l) (u.uniq ⟨b.1, hb, b.2⟩))


attribute [local instance] ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat

variable (D : Models M H ℓ) (hA : A.LiesOverPrime ℓ)

/-- A place extends uniquely to the integral curve. Its special point is the
place obtained by FLT's reduction of Laurent series. -/
theorem Models.lift_place (P : Place Qbar ↥(xHFunctionFieldBar M H)) :
    let S := D.specialize A hA
    ∃! a : SchemeHomOver sp(S.ρ) (c M H ℓ),
      sp(A.subtype) ≫ a.1 = (D.η.points P).1 ∧
      sp(residue ↥A) ≫ a.1 = (S.fibre.points (placeReductionQExpModL S.inputs P)).1 := by
  let S := D.specialize A hA
  obtain ⟨a, ha, hu⟩ := unique_extension D.proper S.ρ S.overBase (D.η.points P)
  refine ⟨a, ⟨ha, ?_⟩, fun b hb => hu b hb.1⟩
  let y : SchemeHomOver sp((residue ↥A).comp S.ρ) (c M H ℓ) :=
    ⟨sp(residue ↥A) ≫ a.1, by rw [Category.assoc, a.2, CommRingCat.ofHom_comp, Spec.map_comp]⟩
  obtain ⟨Q, hQ⟩ := S.fibre.points.surjective y
  have he := S.reduce a P Q ha.symm (congrArg Subtype.val hQ)
  rw [he] at hQ
  exact (congrArg Subtype.val hQ).symm

/-- The extension of a divisor class to the abelian scheme is likewise unique.
In particular its special coordinate is determined by the generic point. -/
theorem Models.lift_class (z : JH M H) :
    let S := D.specialize A hA
    ∃! a : SchemeHomOver sp(S.ρ) D.jac.f,
      sp(A.subtype) ≫ a.1 = (D.jac.pts z).1 ∧
      sp(residue ↥A) ≫ a.1 = (S.pts (reductionQExpModL A (CohCarrier.GammaH M H) z)).1 := by
  let S := D.specialize A hA
  obtain ⟨a, h⟩ := S.lift z
  refine ⟨a, h, fun b hb => ?_⟩
  exact (unique_extension D.jac.abelian.proper S.ρ S.overBase (D.jac.pts z)).unique hb.1 h.1

#print axioms unique_extension
#print axioms Models.lift_place
#print axioms Models.lift_class

end Lifting

section Charts

attribute [local instance] ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat

variable {M ℓ : ℕ} {H : Subgroup (ZMod M)ˣ} [Fact ℓ.Prime]
  {A : ValuationSubring Qbar}

/-- Reduction of a chart ring by integral Laurent expansions, with the
corresponding residue value at every place admitting an integral centre. -/
def ReducesChart (S : Subalgebra (R ℓ) ↥(xHFunctionField M H))
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H)) : Prop :=
  ∃ π : ↥S →+* ↥(xHFunctionFieldC (ResidueField ↥A) M H),
    (∀ b : ↥S, ∃ y : LaurentSeries ↥A,
        coeffMap A.subtype y = coeffEmb Qbar ((b : ↥(xHFunctionField M H)) : LaurentSeries ℚ) ∧
        ((π b) : LaurentSeries (ResidueField ↥A)) = coeffMap (residue ↥A) y) ∧
    ∀ (P : Place Qbar ↥(xHFunctionFieldBar M H)) (β : ↥S →+* ↥A),
      (∀ b : ↥S, (⟨coeffEmb Qbar ((b : ↥(xHFunctionField M H)) : LaurentSeries ℚ),
          coeffEmb_mem_laurentBaseChange Qbar (b : ↥(xHFunctionField M H)).2⟩ :
          ↥(xHFunctionFieldBar M H)) -
        algebraMap Qbar ↥(xHFunctionFieldBar M H) (β b : Qbar) ∈ P.toValuationSubring.nonunits) →
      ∀ b : ↥S, π b - algebraMap (ResidueField ↥A) ↥(xHFunctionFieldC (ResidueField ↥A) M H)
        (residue ↥A (β b)) ∈ (placeReductionQExpModL h P).toValuationSubring.nonunits

/-- On both affine charts the place map used for the Jacobian sends an integral
centre to its coefficientwise reduction. -/
theorem Models.chart_centres [NeZero M] (D : Models M H ℓ) (hℓM : ¬ ℓ ∣ M)
    (hA : A.LiesOverPrime ℓ) :
    let S := D.specialize A hA
    ReducesChart (TwoChartIntegralModel.chartAlgFin (R ℓ) ↥(xHFunctionField M H) (j M H)) S.inputs ∧
    ReducesChart (TwoChartIntegralModel.chartAlgInf (R ℓ) ↥(xHFunctionField M H) (j M H)) S.inputs := by
  let Γ := CohCarrier.GammaH M H
  have hΓ := Gamma1_le_GammaH M H
  have hΓ' := CohCarrier.GammaH_le_Gamma0 H
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have hT := translation_mem_GammaH M H
  let jΓ : ↥(qExpFunctionFieldC ℚ Γ) := j M H
  have hj : Fact (jΓ ≠ 0) := (inferInstance : Fact (j M H ≠ 0))
  have : IsCurveOver Qbar (FBar (qExpFunctionFieldC ℚ Γ)) := by
    obtain ⟨x, hx, hfd⟩ :=
      JOneES.exists_transcendental_finiteDimensional_laurentBaseChange Qbar Γ hT
    exact isCurveOver_of_transcendental_of_perfectField hx hfd
  obtain ⟨_, _, _, _, _, _, πf, πi, hπ⟩ :=
    exists_curveModel_specialFibreIso_twoChartIntegralModel_qExpFunctionFieldC_chartCentre_of_not_dvd
      M Γ hΓ hΓ' ℓ hℓM jΓ rfl
  obtain ⟨hf, hi, -⟩ := hπ A hA
  obtain ⟨r, hr, hfin, hinf⟩ := exists_isPlaceReductionQExpModL_chartCentre_of_not_dvd
    M Γ hΓ hΓ' ℓ hℓM jΓ rfl A hA
  have hrr := r_eq_placeReductionQExpModL Γ hT A r hr (D.specialize A hA).inputs
  subst r
  refine ⟨⟨πf A hA, hf, ?_⟩, ⟨πi A hA, hi, ?_⟩⟩
  · intro P β hβ b
    obtain ⟨y, hy, hπy⟩ := hf b
    exact hfin P β hβ b y (πf A hA b) hy hπy
  · intro P β hβ b
    obtain ⟨y, hy, hπy⟩ := hi b
    exact hinf P β hβ b y (πi A hA b) hy hπy

#print axioms Models.chart_centres

end Charts

end Paper60.OggPort.GoodReduction
