import S5Points
import Theorems.Thm_AlgebraicCurve_CurveModel_exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
import Theorems.Thm_AlgebraicCurve_CurveModel_exists_iso_comp_toBase_eq_placeOfPoint_congr_eq

/-! The two descriptions of geometric automorphisms on the base change
of the rational model, and the precise assertions of Lemmas 5.3 and 5.5. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.OneCorrespondence

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "Pa" => Place Qbar Fa
local notation "Sa" => SemilinearAut Qbar Fa
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

open NeronModelInfra Paper60.Weber
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

open CategoryTheory AlgebraicGeometry

local notation "M" => R.fibre.model

/-- Apply an automorphism of the base change and return to geometric
coordinates on the rational curve. -/
def applyAut (u : (M).C ≅ (M).C) (hu : u.hom ≫ (M).toBase = (M).toBase) (x : Pt) : Pt :=
  R.fibre.coordinates ⟨(R.fibre.coordinates.symm x).val ≫ u.hom, by
    rw [Category.assoc, hu, (R.fibre.coordinates.symm x).property]⟩

theorem action_of_places (u : (M).C ≅ (M).C) (hu : u.hom ≫ (M).toBase = (M).toBase)
    (a : Ga) (h : ∀ x : NeronModelInfra.SchemeHomOver (𝟙 _) (M).toBase,
      (M).pointEquivPlace ⟨x.1 ≫ u.hom, by rw [Category.assoc,hu,x.2]⟩ =
        push a • (M).pointEquivPlace x) :
    applyAut R u hu = action R a := by
  funext x
  change _ = R.fibre.coordinates ((M).pointEquivPlace.symm
    (push a • (M).pointEquivPlace (R.fibre.coordinates.symm x)))
  rw [← h, (M).pointEquivPlace.symm_apply_apply]
  rfl

theorem exists_action (u : (M).C ≅ (M).C) (hu : u.hom ≫ (M).toBase = (M).toBase) :
    ∃ a : Ga, applyAut R u hu = action R a := by
  obtain ⟨τ,hτ⟩ := CurveModel.exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
    Qbar Fa M M u hu
  refine ⟨τ⁻¹, action_of_places R u hu _ ?_⟩
  rw [show push τ⁻¹ = SemilinearAut.ofAlgAut τ from by rw [push, inv_inv]]
  exact hτ

theorem action_algebraic (a : Ga) :
    ∃ (u : (M).C ≅ (M).C) (hu : u.hom ≫ (M).toBase = (M).toBase), applyAut R u hu = action R a := by
  obtain ⟨u,hu,he⟩ := CurveModel.exists_iso_comp_toBase_eq_placeOfPoint_congr_eq a⁻¹ M M
  refine ⟨u,hu,action_of_places R u hu a ?_⟩
  intro x
  refine (he (pointEquivClosedPoint (M).toBase x)).trans ?_
  apply Place.ext
  rw [Place.congrRingEquiv_toValuationSubring, SemilinearAut.smul_toValuationSubring]
  ext f
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    push, ← map_inv, inv_inv, SemilinearAut.ofAlgAut_smul]
  rfl

variable (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (u : R.fibre.model.C ≅ R.fibre.model.C) (hu : u.hom ≫ R.fibre.model.toBase = R.fibre.model.toBase)

include hs in
/-- Lemma 5.3. The single automorphism permutes the cusp fibre. -/
theorem lemma53 (h : Correspondence R ℓ hg (applyAut R u hu)) (x : Pt) :
    R.OverInfinity J (applyAut R u hu x) ↔ R.OverInfinity J x := by
  obtain ⟨a,ha⟩ := exists_action R u hu
  rw [ha] at h ⊢
  exact cusps R hg hs J a h x

/-- Lemma 5.5. For any two marked pairs representing P and uP, the
automorphism orders after removing the central sign coincide. -/
theorem lemma55 (h : Correspondence R ℓ hg (applyAut R u hu))
    (ι : Qbar →ₐ[ℚ] ℂ) (A B : Pair N Δ)
    (he : applyAut R u hu (moduli R hs J ι A.cls).val = (moduli R hs J ι B.cls).val) :
    B.order = A.order := by
  obtain ⟨a,ha⟩ := exists_action R u hu
  rw [ha] at h he
  exact orders R hg hs J a h ι A B he

/-- Every noncusp has such an image pair, unique up to marked isomorphism. -/
theorem image_pair (h : Correspondence R ℓ hg (applyAut R u hu))
    (ι : Qbar →ₐ[ℚ] ℂ) (A : Pair N Δ) :
    ∃ B : Pair N Δ,
      applyAut R u hu (moduli R hs J ι A.cls).val = (moduli R hs J ι B.cls).val ∧
      B.order = A.order ∧ ∀ B' : Pair N Δ,
        applyAut R u hu (moduli R hs J ι A.cls).val = (moduli R hs J ι B'.cls).val →
        Nonempty (BarIso B.mark B'.mark) := by
  let x := moduli R hs J ι A.cls
  let y := applyAut R u hu x.val
  have hy : ¬R.OverInfinity J y := mt (lemma53 R hg hs J u hu h x.val).mp x.property
  obtain ⟨b,hb⟩ := (moduli R hs J ι).surjective ⟨y,hy⟩
  obtain ⟨B,rfl⟩ := Quotient.exists_rep b
  have e : y = (moduli R hs J ι B.cls).val := congrArg Subtype.val hb.symm
  exact ⟨B,e,lemma55 R hg hs J u hu h ι A B e,fun B' e' =>
    (cls_eq B B').mp ((moduli R hs J ι).injective (Subtype.ext (e.symm.trans e')))⟩

#print axioms lemma53
#print axioms lemma55
#print axioms image_pair

end Paper60.OneCorrespondence

