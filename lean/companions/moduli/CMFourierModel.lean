import CMProjection
import CMCorrespondence

/-! A represented Jacobian on the Fourier curve with its coefficient action.
We use the integral curve, section, and geometric fibre from CheckGoodModels. -/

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

open AlgebraicGeometry.SmoothProperCurve
open P2MW.S_ModularCurve_exists_abelianSchemePropertyBundle_model_jH.ModularCurve.JHModelGlue

namespace Generic
variable {R : Type} [CommRing R] [Algebra R Qbar] {X : Scheme.{0}}
    {c : X ⟶ Spec (CommRingCat.of R)} {F : Type} [Field F] [Algebra Qbar F]
    (η : GoodReduction.Fibre c (specMap R Qbar) F)

local notation "cK" => baseChange R c Qbar

def curve : CurveModel Qbar F := by
  let _ := η.iso
  exact η.model.transport cK (asIso η.e) η.overBase

def embed (x : SchemeHomOver (𝟙 base) η.model.toBase) : SchemeHomOver (𝟙 base) cK :=
  ⟨x.1 ≫ η.e, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) η.overBase).trans x.2)⟩

theorem place (x : SchemeHomOver (𝟙 base) η.model.toBase) :
    (curve η).pointEquivPlace (embed η x) = η.model.pointEquivPlace x := by
  let _ := η.iso
  unfold curve
  rw [CurveModel.transport_pointEquivPlace]
  apply congrArg η.model.pointEquivPlace
  apply Subtype.ext
  change (x.1 ≫ η.e) ≫ inv η.e = x.1
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}

local notation "iK" => specMap R Qbar
local notation "εK" => sectionBaseChange (R := R) Qbar ε
local notation "fK" => baseChange R f Qbar

theorem transfer (aj : SchemeHomOver c f) (aj' : SchemeHomOver cK fK)
    (p : SchemeHomOver (𝟙 base) fK ≃ SchemeHomOver iK f)
    (hp : ∀ x : SchemeHomOver (𝟙 base) cK,
      (p (compPt x aj')).1 = x.1 ≫ pullback.fst c iK ≫ aj.1)
    (pts : Pic0 Qbar F ≃ SchemeHomOver (𝟙 base) fK)
    (hn : ∀ x : SchemeHomOver (𝟙 base) cK, ∃ d : Divisor.degZero (K := Qbar) (F := F),
      (d : Divisor Qbar F) = Finsupp.single ((curve η).pointEquivPlace x) 1 -
        Finsupp.single ((curve η).pointEquivPlace εK) 1 ∧ (pts (Pic0.mk d)).1 = x.1 ≫ aj'.1) :
    GoodReduction.Normalized ε aj η (pts.trans p) := by
  intro x s hs
  have he : embed η s = εK := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        (hs.trans (sectionBaseChange_coe_fst (R := R) Qbar ε).symm)
    · exact (embed η s).2.trans (sectionBaseChange_coe_snd (R := R) Qbar ε).symm
  obtain ⟨d, hd, hx⟩ := hn (embed η x)
  rw [← he, place, place] at hd
  refine ⟨d, hd, ?_⟩
  have hh : pts (Pic0.mk d) = compPt (embed η x) aj' := Subtype.ext hx
  rw [Equiv.trans_apply, hh, hp]
  exact Category.assoc _ _ _

end Generic

open GoodReduction
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} {ℓ : ℕ} [Fact ℓ.Prime]
    (M : Models N Δ ℓ)

local notation "FΔ" => (xHFunctionFieldBar N Δ : Type)

include M in
theorem represented_generic : ∃ I : PicModel FΔ, OpenAction I.fourier := by
  have : IsProper (c N Δ ℓ) := M.proper
  have : SmoothOfRelativeDimension 1 (c N Δ ℓ) := M.smooth
  have : GeometricallyIntegral (c N Δ ℓ) := M.integral
  have : IsDiscreteValuationRing (R ℓ) :=
    GaloisRep.isDiscreteValuationRing_ratLocalizedAt ℓ Fact.out
  let ε := M.cusp.sectionMap
  have hmaps : ∀ m : ℕ, ∃ d : SmoothProperCurve.FiniteMapData (c N Δ ℓ) ε,
      m ≤ d.m ∧ d.LevelSetsGenericallyEtale := by
    intro m
    obtain ⟨d, hm, hu⟩ := SmoothProperCurve.exists_finiteMapData_le_isUnit_of_twoAffineOpenCover
      (R ℓ) (c N Δ ℓ) ε M.cover m
    exact ⟨d, hm, SmoothProperCurve.exists_polynomial_isUnit_aeval_imp_etale_levelSet
      (R ℓ) (c N Δ ℓ) ε d.U d.isAffineOpen_U d.mem_U_iff d.f d.m hu d.levelSet_free⟩
  obtain ⟨D, ⟨h⟩, hs, hp, hg⟩ := exists_rep_D (R ℓ) (c N Δ ℓ) ε hmaps
  have hB : AbelianSchemePropertyBundle (R ℓ) D.toBase := by
    refine ⟨hs, hp, ?_, ⟨RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut _ ε) h⟩⟩
    intro x
    have := isConnected_range (D.toBase.fiberι x).continuous
    rwa [Scheme.Hom.range_fiberι] at this
  have : IsCurveOver Qbar FΔ :=
    (isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ).1
  obtain ⟨h', hP⟩ := exists_representsRelSubPic_baseChange (R ℓ) (c N Δ ℓ) ε D h Qbar
  let C := Generic.curve M.η
  let s := sectionBaseChange (R := R ℓ) Qbar ε
  obtain ⟨a, h0, hf, pts, add, norm⟩ := marked_points Qbar FΔ C s (D.baseChange Qbar) h'
  let I : PicModel FΔ :=
    ⟨C, s, D.baseChange Qbar, h', a, h0, hf, hB.baseChange_of_field (generic ℓ), pts, add, norm⟩
  obtain ⟨L, aj, p, proj, mul, hAJ⟩ :=
    projection_compat (R ℓ) (c N Δ ℓ) ε D h h' hP a (hf Qbar (𝟙 _))
  let _ := M.η.iso
  have hgal := galois_pts_of_abelJacobi_normalised (xHFunctionField N Δ) ℓ (c N Δ ℓ) ε
    M.η.model M.η.e M.η.overBase (fun σ x y eq => by
      apply M.galois
      simp only [GoodReduction.Fibre.points, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact eq) L aj (pts.trans p)
    (fun x y => (congrArg p (add x y)).trans (mul (pts x) (pts y)))
    (Generic.transfer M.η ε aj a p hAJ pts norm)
  refine ⟨I, open_of_pullback (R := R ℓ) (f := D.toBase) (fun σ r => σ.commutes r.val)
    I.fourier (fun σ x => ?_)⟩
  have hh := hgal σ x
  simp only [Equiv.trans_apply, proj] at hh
  exact hh

theorem exists_fourier_model (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    ∃ I : PicModel ↥(xHFunctionFieldBar N Δ), OpenAction I.fourier := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M⟩ := models_nonempty N Δ p (fun hd =>
    Nat.not_succ_le_self N (h.trans (Nat.le_of_dvd (NeZero.pos _) hd)))
  exact represented_generic M

#print axioms exists_fourier_model

end
end Paper60.CMComparison
