import WeberTwist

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

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable (hN : 2 ≤ N) {V : WeierstrassCurve Qbar} {z : ℍ}

variable {s : XH V.toAffine.Point N Δ}

open CategoryTheory

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

theorem interior_of_over (ι : Qbar →ₐ[ℚ] ℂ) {a : Qbar} {v : Pa} (ha : IsOver N Δ a v) :
    ∃ z : ℍ, arithmeticPoint N Δ ι v = qG z := by
  have hn := sub_ne_zero.mpr (RationalCurve.j_ne_constant (N := N) (Δ := Δ) a)
  have he : ¬ IsArithmeticCusp N Δ v := by
    intro hp
    apply hp
    rw [IsOver, RationalCurve.jBar_eq] at ha
    simpa only [sub_add_cancel] using add_mem
      ((v.mem_iff_ord_nonneg hn).mpr ha.le) (v.algebraMap_mem' a)
  cases hz : arithmeticPoint N Δ ι v with
  | ofCusp c => exact (he ((isArithmeticCusp_iff N Δ ι _).mpr ⟨c,hz⟩)).elim
  | ofQuotient u =>
    obtain ⟨z,rfl⟩ := Quotient.exists_rep u
    exact ⟨z,rfl⟩

theorem level_one [V.IsElliptic] (hN : N = 1) (hj : (curve z).j = ι V.j) :
    Nonempty (Presentation ι V s z) := by
  obtain ⟨e⟩ := Change.exists_of_j (U := V.map ι.toRingHom) (V := curve z)
    (by rw [map_j,hj]; rfl)
  obtain ⟨P,hP,hs⟩ := s.property
  have hp := nsmul_of_addOrderOf_eq hP
  have hq := nsmul_of_addOrderOf_eq (point_order z N)
  rw [hN, one_smul] at hp
  have hq' : point z (1 / (N : ℂ)) = 0 := by
    simpa only [hN,one_smul] using hq
  refine ⟨e,?_⟩
  change e.e.toAddMonoidHom '' (scalar ι V '' s.val) = orb Δ (point z (1 / (N : ℂ)))
  rw [hs, image_orb, image_orb, hp, map_zero, map_zero, hq']

theorem transport [V.IsElliptic] (h : Compatible ι κ) (p : Presentation ι V s z)
    (r : Gal) (v : Pa) (hv : arithmeticPoint N Δ ι v = qG z) :
    ∃ w : ℍ, arithmeticPoint N Δ ι (cyclotomicDiamondGalois N Δ κ r • v) = qG w ∧
      Nonempty (Presentation ι (V.map (r : Qbar →+* Qbar)) (conjugate r s) w) := by
  obtain ⟨u,hu⟩ := point_exists (N := N) (Δ := ⊥) (change_j p.iso)
  have he : arithmeticPoint N Δ ι v = compactifiedQuotientMap bottom_le (arithmeticPoint N ⊥ ι u) := by
    rw [hv,hu,compactifiedQuotientMap_ofQuotient]
    rfl
  have hg := forget_galois κ r v u he
  have ho := (RationalCurve.isOver_galois (κ := κ) r u V.j).mpr (point_isOver p u hu)
  obtain ⟨w,hw⟩ := interior_of_over ι ho
  refine ⟨w,?_,?_⟩
  · rw [hg,hw,compactifiedQuotientMap_ofQuotient]
    rfl
  · by_cases hN : 2 ≤ N
    · exact full_galois h hN p r u hu hw
    · apply level_one (by have := NeZero.pos N; omega)
      rw [map_j]
      exact on_j ho hw

/-- All fibres, including j = 0 and j = 1728. The image of a geometric
point under precomposition by Spec(r) represents the pair obtained by
applying r to the coefficients of the equation and to the coordinates
of every marked point. -/
theorem represents_galois [V.IsElliptic] (h : Compatible ι κ) (r : Gal) {x y : Pt}
    (hy : y.val = specAut r ≫ x.val) (hx : Represents R ι x s) :
    Represents R ι y (conjugate r s) := by
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  have he : R.points.symm y = cyclotomicDiamondGalois N Δ κ r • R.points.symm x := by
    apply R.points.injective
    apply Subtype.ext
    rw [R.points_galois, R.points.apply_symm_apply, R.points.apply_symm_apply, hy]
  obtain ⟨w,hw,hp⟩ := transport h p r (R.points.symm x) hz
  exact ⟨w, by rw [Weighted.realize,Function.comp_apply,he,hw], hp⟩

end Paper60.Weber
