import WeberFourier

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

local notation "X" => Analytic.Curve ΓΔ

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier
open ModularForm (E₄ E₆)

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "Γb" => gammaDelta N ⊥
local notation "Gb" => Analytic.projectiveGroup Γb
local notation "Xb" => Analytic.Curve Γb
local notation "qb" => (fun τ : ℍ => ofQuotient (Γ := Gb) (Quotient.mk'' τ))

open P2MW.S_PeriodPair_jLattice_ofTau.PeriodPair (kw_g₂_ofTau kw_g₃_ofTau)

attribute [local instance] curve_elliptic

theorem c4 (z : ℍ) : (curve z).c₄ = 16 * (π : ℂ)^4 * E₄ z := by
  rw [PeriodPair.weierstrassCurve_c₄, pair, kw_g₂_ofTau]
  ring

theorem c6 (z : ℍ) : (curve z).c₆ = 64 * (π : ℂ)^6 * E₆ z := by
  simp only [curve, pair, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, PeriodPair.weierstrassCurve_a₁FLT, PeriodPair.weierstrassCurve_a₂FLT,
    PeriodPair.weierstrassCurve_a₃FLT, PeriodPair.weierstrassCurve_a₄FLT,
    PeriodPair.weierstrassCurve_a₆FLT,
    kw_g₃_ofTau]
  ring

theorem e6_ne {z : ℍ} (h : (curve z).j ≠ 1728) : E₆ z ≠ 0 := by
  intro he
  apply h
  have hc : (curve z).c₆ = 0 := by rw [c6, he, mul_zero]
  have hid := (curve z).c_relation.symm
  rw [hc, zero_pow (by decide : 2 ≠ 0), sub_zero] at hid
  rw [WeierstrassCurve.j_eq, mul_comm, ← div_eq_mul_inv, hid,
    mul_div_cancel_right₀ _ (pair z).discriminant_ne_zero.weierstrassCurve_Δ_ne_zero]

omit [NeZero N] in
theorem point_mul (z : ℍ) (t : ℕ) :
    t • point z (1 / (N : ℂ)) = point z ((t : ℂ) / (N : ℂ)) := by
  change t • pointMap z _ = pointMap z _
  rw [← map_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem point_mul_ne (hN : 2 ≤ N) (z : ℍ) (t : (ZMod N)ˣ) :
    (t : ZMod N).val • point z (1 / (N : ℂ)) ≠ 0 := by
  have ho := Nat.Coprime.addOrderOf_nsmul (y := point z (1 / (N : ℂ)))
    (m := (t : ZMod N).val) (by rw [point_order]; exact (ZMod.val_coe_unit_coprime t).symm)
  intro h
  rw [h, addOrderOf_zero, point_order] at ho
  omega

theorem wv_point (hN : 2 ≤ N) (z : ℍ) (t : (ZMod N)ˣ) :
    wv (curve z) ((t : ZMod N).val • point z (1 / (N : ℂ))) =
      -(W N t z * E₄ z) / E₆ z := by
  have hn := point_mul_ne hN z t
  rw [point_mul, ne_eq, point_zero] at hn
  have hw : W N t z =
      12 * ((2 * π * Complex.I) ^ 2)⁻¹ * (pair z).weierstrassP ((t : ZMod N).val / (N : ℂ)) :=
    (PeriodPair.exists_gamma1_two_eq_weierstrassP_and_slash_and_qExpansion_coeff N).choose_spec.1
      PeriodPair.ofTau (fun _ => ⟨rfl,rfl⟩) _ _
  have hb : (curve z).b₂ = 0 := by
    simp [curve, WeierstrassCurve.b₂]
  rw [point_mul, point, PeriodPair.toPoint_of_notMem _ _ hn, wv_some, c4, c6, hb, hw,
    mul_pow, Complex.I_sq]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases he : E₆ z = 0
  · simp [he]
  field_simp
  ring

theorem weber_function (hN : 2 ≤ N) (t : (ZMod N)ˣ) :
    ∃ R : MeromorphicFunction Xb,
      analyticQExpansion N ⊥ R = weberSeries ℂ N (μ N) t ∧
      ∀ z : ℍ, (curve z).j ≠ 1728 → R (qb z) =
        ((wv (curve z) ((t : ZMod N).val • point z (1 / (N : ℂ))) : ℂ) : OnePoint ℂ) := by
  obtain ⟨R, he, h⟩ := weber_ratio hN t
  exact ⟨R, he, fun z hz => by rw [h z (e6_ne hz), wv_point hN]⟩

end Paper60.Weber
