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

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

open private levelRoot_image_isPrimitive from CheckCyclotomicDescent

/-- For any descent datum there exists a compatible embedding into ℂ. -/
theorem exists_compatible (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) :
    ∃ ι : Qbar →ₐ[ℚ] ℂ, Compatible ι κ := by
  let e : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have he := (levelRoot_image_isPrimitive N κ).map_of_injective e.injective
  obtain ⟨i, hi, hpow⟩ := he.eq_pow_of_pow_eq_one (hμ N).pow_eq_one
  have hc := (he.pow_iff_coprime (NeZero.pos _) i).mp (hpow.symm ▸ hμ N)
  let d := ZMod.unitOfCoprime i hc
  obtain ⟨s, hs⟩ := levelCyclotomicCharacter_surjective N κ d
  refine ⟨e.comp s.toAlgHom, ?_⟩
  change e (s (κ (levelCyclotomicRoot N))) = μ N
  rw [(levelCyclotomicCharacter_eq_iff N κ s d).mp hs, map_pow,
    show (d : ZMod N) = (i : ZMod N) from rfl, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  exact hpow

end Paper60.Weber
