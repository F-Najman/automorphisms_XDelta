import WeberIsogeny

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra Paper60.Descent Paper60.Weighted
open OnePoint
open scoped Real OnePoint

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

variable {V U : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ} {t : XH U.toAffine.Point N Δ}
  {z w : ℍ}

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

/-- This relation uses the rational curve, the fixed extension of constants
and actual elliptic-curve isomorphisms. -/
def Represents (ι : Qbar →ₐ[ℚ] ℂ) (x : Pt)
    {A : WeierstrassCurve Qbar} (r : XH A.toAffine.Point N Δ) : Prop :=
  ∃ z : ℍ, realize ι R x = qG z ∧ Nonempty (Presentation ι A r z)

theorem isOver_of_point (P : Pa) (hz : arithmeticPoint N Δ ι P = qG z) :
    ∃ a : Qbar, IsOver N Δ a P := by
  have hm : arithmeticJ N Δ ∈ P.toValuationSubring := by
    by_contra hn
    obtain ⟨c,hc⟩ := (isArithmeticCusp_iff N Δ ι P).mp hn
    rw [hz] at hc
    contradiction
  let a := P.evalAt (arithmeticJ N Δ)
  refine ⟨a, ?_⟩
  have he := eval_residue P _ hm
  have hn := sub_ne_zero.mpr (RationalCurve.j_ne_constant (N := N) (Δ := Δ) a)
  rw [ValuationSubring.mem_nonunits_iff_or, or_iff_right hn,
    P.mem_iff_ord_nonneg (inv_ne_zero hn), P.ord_inv, not_le, neg_lt_zero] at he
  rw [IsOver, RationalCurve.jBar_eq]
  exact he

theorem presentation_exists (Δ : Subgroup (ZMod N)ˣ) {a : Qbar} (hj : (curve z).j = ι a) :
    ∃ r : Marking N Δ a, Nonempty (Presentation ι (fibre a) r z) := by
  obtain ⟨e⟩ := Change.exists_of_j (U := (fibre a).map ι.toRingHom) (V := curve z)
    (by rw [map_j, fibre_j, hj]; rfl)
  let P := e.e.symm (point z (1 / (N : ℂ)))
  have ho : addOrderOf P = N := (e.e.symm.addOrderOf_eq _).trans (point_order z N)
  obtain ⟨Q,hQ⟩ := scalar_torsion ι (fibre a) N P (nsmul_of_addOrderOf_eq ho)
  have he : addOrderOf Q = N := by
    rw [← addOrderOf_injective _ (ringPointMap_injective (fibre a) ι.toRingHom) Q]
    exact (congrArg addOrderOf hQ).trans ho
  refine ⟨⟨orb Δ Q, Q, he, rfl⟩, ⟨e, ?_⟩⟩
  change e.e.toAddMonoidHom '' (scalar ι (fibre a) '' orb Δ Q) = _
  rw [image_orb, hQ, image_orb, AddEquiv.coe_toAddMonoidHom, show e.e P = _ from e.e.apply_symm_apply _]
  rfl

theorem model_at (ι : Qbar →ₐ[ℚ] ℂ) (x : Pt) (hz : realize ι R x = qG z) :
    ∃ (a : Qbar) (r : Marking N Δ a), R.HasJ x a ∧ Nonempty (Presentation ι (fibre a) r z) := by
  obtain ⟨a,ha⟩ := isOver_of_point (P := R.points.symm x) hz
  obtain ⟨r, hr⟩ := presentation_exists Δ (on_j ha hz)
  have hm := (R.hasJ_iff_isOver _ _).mpr ha
  rw [R.points.apply_symm_apply] at hm
  exact ⟨a,r,hm,hr⟩

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

theorem exists_model (ι : Qbar →ₐ[ℚ] ℂ) {L : CurveModel ℚ (RatFunc ℚ)}
    (J : JMap N Δ κ R.model L) (x : Pt) (hx : ¬R.OverInfinity J x) :
    ∃ (a : Qbar) (r : Marking N Δ a), R.HasJ x a ∧ Represents R ι x (A := fibre a) r := by
  obtain ⟨z,hz⟩ := (finite_iff ι R J x).mp hx
  obtain ⟨a,r,ha,hr⟩ := model_at R ι x hz
  exact ⟨a,r,ha,z,hz,hr⟩

theorem represents_ordinary (h : Compatible ι κ) (hN : 2 ≤ N)
    {a : Qbar} (h₀ : a ≠ 0) (h₁ : a ≠ 1728) (x : {x : Pt // R.HasJ x a}) :
    Represents R ι x.val (R.ordinary hN h₀ h₁ x) := by
  have he : ¬ IsArithmeticCusp N Δ (R.points.symm x.val) := by
    have hh := (R.hasJ_iff_residue (R.points.symm x.val) a).mp
      (by rw [R.points.apply_symm_apply]; exact x.property)
    intro hn
    apply hn
    simpa only [sub_add_cancel] using add_mem
      (P2MW.S_AlgebraicCurve_CurveModel_eq_pointEquivPlace_of_forall_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_of_baseChange.ChartValueUnique.mem_of_mem_nonunits
        _ hh) ((R.points.symm x.val).algebraMap_mem' a)
  rw [isArithmeticCusp_iff N Δ ι] at he
  change ¬ ∃ c, realize ι R x.val = ofCusp c at he
  cases hq : realize ι R x.val with
  | ofCusp c => exact (he ⟨c,hq⟩).elim
  | ofQuotient u =>
    obtain ⟨z,rfl⟩ := Quotient.exists_rep u
    exact ⟨z,hq,ordinary_presentation h hN R h₀ h₁ x hq⟩

end Paper60.Weber
