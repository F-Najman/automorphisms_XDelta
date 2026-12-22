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
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine

local notation "Fb" => xHFunctionFieldBar N ⊥
local notation "Pb" => Place Qbar Fb

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry)
open private exists_complexFourierPlaceLift_of_notMem from CheckPicardCoefficientExtension

local notation "incl" => fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le

theorem incl_meromorphic (ι : Qbar →ₐ[ℚ] ℂ) (f : Fa) :
    fourierMeromorphic N ⊥ ι (incl f) =
      compactifiedQuotientComap bottom_le (fourierMeromorphic N Δ ι f) := by
  apply (show Function.Injective (analyticQExpansion N ⊥) from (analyticQExpansion N ⊥).injective)
  rw [bottom_exp, fourierMeromorphic_qExpansion, fourierMeromorphic_qExpansion, fourierForget_coe]

theorem over_iff (ι : Qbar →ₐ[ℚ] ℂ) (P : Pa) (Q : Pb) :
    (∀ f : Fa, incl f ∈ Q.toValuationSubring ↔ f ∈ P.toValuationSubring) ↔
      arithmeticPoint N Δ ι P = compactifiedQuotientMap bottom_le (arithmeticPoint N ⊥ ι Q) := by
  rw [arithmeticPoint_iff]
  apply forall_congr'
  intro f
  rw [((arithmeticPoint_iff N ⊥ ι Q _).mp rfl), incl_meromorphic,
    compactifiedQuotientComap_apply]
  exact iff_comm

end Paper60.Weber
