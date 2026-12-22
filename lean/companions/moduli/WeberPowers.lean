import WeberDivisor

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

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine

open ModularForm (E₄ E₆)
open private formExpansion one_mem_strictPeriods_group from CheckAnalyticFieldComparison
open P2MW.S_ModularCurve_exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq.W769
    (intSeriesC_eisenstein4_ne_zero)
local notation "Fb" => xHFunctionFieldBar N ⊥

variable (κ) (hN : 2 ≤ N)

/-- The coefficient of the degree-one orbit polynomial, with the sign reversed. -/
def raw (hN : 2 ≤ N) : Fb := -orbitCoeff N ⊥ κ hN 0

/-- At 1728 the square cancels the pole. At 0 the cube cancels the
extra zero. Both corrections use the same rational function of j. -/
def corrected (hN : 2 ≤ N) (d : ℕ) : Fb :=
  (jBar N ⊥ - 1728) / jBar N ⊥ * raw κ hN ^ d

theorem corrected_fixed (d : ℕ) : corrected κ hN d ∈ twistedInvariants N ⊥ κ := by
  obtain ⟨hj,hc,-⟩ := orbitCoeff_spec N ⊥ κ hN
  exact mul_mem (div_mem (sub_mem hj (by norm_num)) hj) (pow_mem (neg_mem (hc 0)) _)

variable {κ}

theorem raw_exp (h : Compatible ι κ) :
    analyticQExpansion N ⊥ (fourierMeromorphic N ⊥ ι (raw κ hN)) =
      weberSeries ℂ N (μ N) 1 := by
  have hc : (raw κ hN : LaurentSeries Qbar) = weberSeries Qbar N (κ (levelCyclotomicRoot N)) 1 := by
    change -(orbitCoeffSeries N ⊥ κ 0) = _
    rw [orbitCoeffSeries, Finset.prod_eq_single (1 : (⊥ : Subgroup (ZMod N)ˣ))]
    · simp
    · exact fun u _ h => (h (Subsingleton.elim u _)).elim
    · simp
      intro h
      exact (h (Subsingleton.elim _ _)).elim
  rw [fourierMeromorphic_qExpansion, hc, embed_series h]

theorem e4_exp_ne : formExpansion E₄ ≠ 0 := by
  rw [formExpansion, qExpansion_E4_eq_map_eisenstein4]
  exact intSeriesC_eisenstein4_ne_zero ℂ

theorem correction :
    (jqModC ℂ - 1728) / jqModC ℂ = formExpansion E₆ ^ 2 / formExpansion E₄ ^ 3 := by
  have h₄ := e4_exp_ne
  rw [e4_exp] at h₄
  have hd : (tateLaurent ℂ).Δ ≠ 0 := (tateLaurent ℂ).isUnit_Δ.ne_zero
  have hc := (tateLaurent ℂ).c_relation
  rw [e4_exp, e6_exp, ← j_tateLaurent, j_eq]
  field_simp
  linear_combination -hc

def firstForm (N : ℕ) [NeZero N] := weightTwo N 1

theorem first_exp (hN : 2 ≤ N) :
    weberSeries ℂ N (μ N) 1 = -(formExpansion (firstForm N) * formExpansion E₄) /
      formExpansion E₆ := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  rw [firstForm, weightTwo_exp _ one_ne_zero, e4_exp, e6_exp, mul_comm]
  erw [neg_div_neg_eq]
  rfl

theorem corrected_exp (h : Compatible ι κ) (d : ℕ) :
    analyticQExpansion N ⊥ (fourierMeromorphic N ⊥ ι (corrected κ hN d)) =
      formExpansion E₆ ^ 2 / formExpansion E₄ ^ 3 *
        (-(formExpansion (firstForm N) * formExpansion E₄) / formExpansion E₆) ^ d := by
  have hj : analyticQExpansion N ⊥ (fourierMeromorphic N ⊥ ι (jBar N ⊥)) = jqModC ℂ := by
    rw [RationalCurve.jBar_eq]
    change analyticQExpansion N ⊥ ((analyticFourierEquiv N ⊥).symm
      (complexFourierEmbedding ι _ (arithmeticJ N ⊥))) = _
    rw [arithmeticJ_complex, AlgEquiv.symm_apply_apply, analyticQExpansion_j]
  rw [corrected, map_mul, map_div₀, map_sub, map_ofNat, map_pow,
    map_mul, map_div₀, map_sub, map_ofNat, map_pow, hj, correction, raw_exp hN h, first_exp hN]

theorem square_exp (h : Compatible ι κ) :
    analyticQExpansion N ⊥ (fourierMeromorphic N ⊥ ι (corrected κ hN 2)) =
      formExpansion (firstForm N) ^ 2 / formExpansion E₄ := by
  have h₄ := e4_exp_ne
  have h₆ := e6_exp_ne
  rw [corrected_exp hN h]
  field_simp

theorem cube_exp (h : Compatible ι κ) :
    analyticQExpansion N ⊥ (fourierMeromorphic N ⊥ ι (corrected κ hN 3)) =
      -(formExpansion (firstForm N) ^ 3) / formExpansion E₆ := by
  have h₄ := e4_exp_ne
  have h₆ := e6_exp_ne
  rw [corrected_exp hN h]
  field_simp

end Paper60.Weber
