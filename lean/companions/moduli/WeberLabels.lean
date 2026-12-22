import WeberClasses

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

open CategoryTheory

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
attribute [local instance high] RatFunc.instAlgebraOfPolynomial
variable {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry)
open private normalizedMark_zsmul_eq_of_intCast_eq from CheckPaper60DiamondNormalization

def relabel (d : (ZMod N)ˣ) (s : XH V.toAffine.Point N Δ) : XH V.toAffine.Point N Δ := by
  refine ⟨nsmulAddMonoidHom (d : ZMod N).val '' s.val,?_⟩
  obtain ⟨P,hP,h⟩ := s.property
  refine ⟨(d : ZMod N).val • P,?_,?_⟩
  · rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime d).symm), hP]
  · rw [h,image_orb]; rfl

def Pair.diamond (d : (ZMod N)ˣ) (a : Pair N Δ) : Pair N Δ :=
  ⟨a.E,a.elliptic,relabel d a.mark⟩

theorem label_exists (d : (ZMod N)ˣ) : ∃ γ : Gamma0 N, gamma0UnitMap N γ = d := by
  obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag N d⁻¹
  have he := gamma0Units_eq_of_entry N γ d⁻¹⁻¹ hγ1
  rw [inv_inv] at he
  refine ⟨γ, ?_⟩
  rw [← he]
  exact Units.ext rfl

theorem normalized_label (γ : Gamma0 N) (z : ℍ) :
    point z (factor γ.val z / N) =
      ((gamma0UnitMap N γ : ZMod N).val) • point z (1 / (N : ℂ)) := by
  have h := modularTorusMap_mark N γ.property z
  have he : (γ.val 1 1 : ZMod N) = (((gamma0UnitMap N γ : ZMod N).val : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  rw [normalizedMark_zsmul_eq_of_intCast_eq z he, natCast_zsmul] at h
  have hh := congrArg (uniformize z) h
  change uniformize z (torusPoint z (factor γ.val z * (1 / (N : ℂ)))) = _ at hh
  rw [uniformize_mk, ← mul_div_assoc, mul_one, map_nsmul] at hh
  exact hh

theorem presentation_diamond [V.IsElliptic] (γ : Gamma0 N) (p : Presentation ι V s z) :
    Nonempty (Presentation ι V (relabel (gamma0UnitMap N γ) s) (γ.val • z)) := by
  have hj : (curve (γ.val • z)).j = ι V.j :=
    (curve_j _).trans ((TauCeti.ModularForm.j_smul γ.val z).trans
      ((curve_j z).symm.trans (change_j p.iso)))
  by_cases hN : 2 ≤ N
  · let d := gamma0UnitMap N γ
    obtain ⟨P,hP,hS,he⟩ := representative p
    have ho : addOrderOf ((d : ZMod N).val • P) = N := by
      rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime d).symm),hP]
    refine presentation_of_powers hN Δ hj _ ho ?_ ?_
    · change nsmulAddMonoidHom (d : ZMod N).val '' s.val = _
      rw [hS,image_orb]; rfl
    · intro k hk _
      have hn : point z (factor γ.val z / N) ≠ 0 := by
        rw [normalized_label]
        exact point_mul_ne hN z _
      have he' : p.iso.e (scalar ι V ((d : ZMod N).val • P)) = point z (factor γ.val z / N) := by
        rw [map_nsmul, map_nsmul, he, normalized_label]
      rw [power_sl γ.val z hN hn k hk, ← he', p.iso.formula, power_change k hk,
        scalar, power_map]
      rfl
  · exact level_one (by have := NeZero.pos N; omega) hj

def move (d : (ZMod N)ˣ) (x : Pt) : Pt :=
  R.points (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) • R.points.symm x)

theorem represents_diamond [V.IsElliptic] (d : (ZMod N)ˣ)
    {x : Pt} (hx : Represents R ι x s) : Represents R ι (move R d x) (relabel d s) := by
  obtain ⟨γ,rfl⟩ := label_exists d
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  refine ⟨γ.val • z, ?_, presentation_diamond γ p⟩
  change arithmeticPoint N Δ ι (R.points.symm x) = qG z at hz
  rw [Weighted.realize, Function.comp_apply, move, R.points.symm_apply_apply,
    arithmeticPoint_diamond, hz, analyticDiamond_ofQuotient]

theorem moduli_diamond (ι : Qbar →ₐ[ℚ] ℂ) (d : (ZMod N)ˣ) (a : Pair N Δ) :
    (moduli R hs J ι (a.diamond d).cls).val = move R d (moduli R hs J ι a.cls).val :=
  (represents_unique R hs ι (a.diamond d).mark).unique
    (pairPoint_spec R hs ι _) (represents_diamond R d (pairPoint_spec R hs ι a))

end Paper60.Weber
