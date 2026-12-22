import WeberPowers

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

local notation "Fa" => xHFunctionFieldBar N Δ

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry)
open private exists_complexFourierPlaceLift_of_notMem from CheckPicardCoefficientExtension

local notation "incl" => fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le

theorem incl_diamond (d : (ZMod N)ˣ) (f : Fa) :
    incl (diamondAutHBar N Δ d f) = diamondAutHBar N ⊥ d (incl f) := by
  have hM : (N : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨ρ, hρ, -⟩ := ModularCurve.exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff
    Qbar N hM
  obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag N d⁻¹
  have hγ : CohCarrier.gamma0Units N γ = d := by
    have := gamma0Units_eq_of_entry N γ d⁻¹⁻¹ hγ1
    rwa [inv_inv] at this
  have hh (g : Fa) : inclBar N ⊥ (incl g) = inclBar N Δ g :=
    Subtype.ext (fourierForget_coe N (Δ := ⊥) (Δ' := Δ) bot_le g)
  have he := rho_inclBar N Δ ρ hρ γ f
  have he' := rho_inclBar N ⊥ ρ hρ γ (incl f)
  rw [hγ] at he
  rw [hγ, hh] at he'
  apply RingHom.injective (inclBar N ⊥).toRingHom
  exact (hh (diamondAutHBar N Δ d f)).trans (he.symm.trans he')

end Paper60.Weber
