import WeightedScheme
import MarkedOrdinary
import P2M.Sol.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum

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
open private formExpansion exists_analyticRatio one_mem_strictPeriods_group from CheckAnalyticFieldComparison

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

open P2MW.S_ModularCurve_exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq.W769
    (intSeriesC_eisenstein4 intSeriesC_eisenstein6 intSeriesC_eisenstein6_ne_zero)
open ModularForm (E₄ E₆)
open UpperHalfPlane (qExpansion)

/-- The primitive root determined by the analytic coordinate 1/N. -/
def Compatible (ι : Qbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) : Prop :=
  ι (κ (levelCyclotomicRoot N)) = μ N

theorem embed_integral (ι : Qbar →ₐ[ℚ] ℂ) (p : PowerSeries ℤ) :
    coeffMap ι.toRingHom (laurentOfInt Qbar p) = laurentOfInt ℂ p := by
  have hp (K : Type) [Field K] :
      p.map (Int.castRingHom K) = PowerSeries.mk fun n => ((PowerSeries.coeff n p : ℤ) : K) := by
    ext n; simp
  rw [laurentOfInt_apply, laurentOfInt_apply, hp, hp]
  exact Paper60.Descent.coeffMap_toricPowerSeries ι.toRingHom _ _ fun n => map_intCast _ _

theorem embed_series (h : Compatible ι κ) (t : (ZMod N)ˣ) :
    coeffMap ι.toRingHom (weberSeries Qbar N (κ (levelCyclotomicRoot N)) t) =
      weberSeries ℂ N (μ N) t := by
  have hx := congrArg Prod.fst (Paper60.Descent.coeffMap_toricPoint ι.toRingHom 1
    (κ (levelCyclotomicRoot N) ^ (t : ZMod N).val))
  dsimp only at hx
  rw [map_pow, show ι.toRingHom (κ (levelCyclotomicRoot N)) = μ N from h] at hx
  simp only [weberSeries, tateLaurent_c₄_eq, tateLaurent_c₆_eq, map_div₀, map_mul, map_add,
    map_one, map_ofNat, embed_integral, hx]

/-- A ratio of forms takes the actual finite value at each point where
the denominator is nonzero. This also handles zeros of the numerator. -/
theorem ratio {k : ℤ} (f g : ModularForm (ΓΔ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : formExpansion g ≠ 0) :
    ∃ R : MeromorphicFunction X,
      analyticQExpansion N Δ R = formExpansion f / formExpansion g ∧
      ∀ z : ℍ, g z ≠ 0 → R (qG z) = ((f z / g z : ℂ) : OnePoint ℂ) := by
  obtain ⟨R, hR, h⟩ := exists_analyticRatio N Δ f g hg
  refine ⟨R, hR, fun z hz => ?_⟩
  have val := h z hz
  by_cases hp : R (qG z) = ∞
  · have hf : f z / g z = 0 := val.symm.trans (MeromorphicFunction.finitePart_of_eq_infty hp)
    obtain ⟨S, hS, h'⟩ := exists_analyticRatio N Δ (f + g) g hg
    have he : S - 1 = R := by
      apply (show Function.Injective (analyticQExpansion N Δ) from (analyticQExpansion N Δ).injective)
      have ha : formExpansion ⇑(f + g) = formExpansion f + formExpansion g := by
        change formExpansion (⇑f + ⇑g) = _
        unfold formExpansion
        rw [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_group N Δ), map_add]
      rw [map_sub, map_one, hS, hR, ha, add_div, div_self hg, add_sub_cancel_right]
    have hs : S.finitePart (qG z) = 1 := by
      rw [h' z hz, show (f + g) z = f z + g z from rfl, add_div, hf, div_self hz, zero_add]
    have hne : S (qG z) ≠ ∞ :=
      fun h₁ => one_ne_zero (hs.symm.trans (MeromorphicFunction.finitePart_of_eq_infty h₁))
    have ht := MeromorphicFunction.sub_apply_of_eq_coe
      (MeromorphicFunction.coe_finitePart hne).symm
      (show (1 : MeromorphicFunction X) (qG z) = ((1 : ℂ) : OnePoint ℂ) from by
        rw [MeromorphicFunction.coe_one])
    rw [he, hp] at ht
    exact (OnePoint.coe_ne_infty _ ht.symm).elim
  · rw [← MeromorphicFunction.coe_finitePart hp, val]

local notation "Γb" => gammaDelta N ⊥
local notation "Gb" => Analytic.projectiveGroup Γb
local notation "Xb" => Analytic.Curve Γb
local notation "qb" => (fun τ : ℍ => ofQuotient (Γ := Gb) (Quotient.mk'' τ))

variable (N) in
def weightTwo (t : ZMod N) :
    ModularForm (Γb : Subgroup (GL (Fin 2) ℝ)) 2 :=
  restrictForm (Subgroup.map_mono (by rw [← gammaH_eq_gammaDelta, GammaH_bot])) (W N t)

theorem weightTwo_exp (t : ZMod N) (ht : t ≠ 0) :
    formExpansion (weightTwo N t) =
      1 + 12 * (toricPoint ℂ 1 (μ N ^ t.val)).1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 (W N t)) = _
  rw [qExpansion_W N t ht, wS_eq', ψ_apply, toricPoint_fst_eq, map_add, map_one,
    map_mul, map_ofNat]

theorem e4_exp : formExpansion E₄ = (tateLaurent ℂ).c₄ := by
  rw [formExpansion, qExpansion_E4_eq_map_eisenstein4]
  exact intSeriesC_eisenstein4 ℂ

theorem e6_exp : formExpansion E₆ = -(tateLaurent ℂ).c₆ := by
  rw [formExpansion, qExpansion_E6_eq_map_mk]
  exact intSeriesC_eisenstein6 ℂ

theorem e6_exp_ne : formExpansion E₆ ≠ 0 := by
  rw [formExpansion, qExpansion_E6_eq_map_mk]
  exact intSeriesC_eisenstein6_ne_zero ℂ

theorem weber_ratio (hN : 2 ≤ N) (t : (ZMod N)ˣ) :
    ∃ R : MeromorphicFunction Xb,
      analyticQExpansion N ⊥ R = weberSeries ℂ N (μ N) t ∧
      ∀ z : ℍ, E₆ z ≠ 0 → R (qb z) = ((-(W N t z * E₄ z) / E₆ z : ℂ) : OnePoint ℂ) := by
  let f₄ : ModularForm (Γb : Subgroup (GL (Fin 2) ℝ)) 4 :=
    restrictForm (Subgroup.map_le_range _ _) E₄
  let f₆ : ModularForm (Γb : Subgroup (GL (Fin 2) ℝ)) 6 :=
    restrictForm (Subgroup.map_le_range _ _) E₆
  let f : ModularForm (Γb : Subgroup (GL (Fin 2) ℝ)) 6 :=
    ((weightTwo N t).mul f₄).mcast (by norm_num)
  obtain ⟨R, hR, h⟩ := ratio (N := N) (Δ := ⊥) (-f) f₆ e6_exp_ne
  refine ⟨R, hR.trans ?_, h⟩
  have ht : (t : ZMod N) ≠ 0 := by
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
    exact t.ne_zero
  have hf : formExpansion (-f) = -(formExpansion (weightTwo N t) * formExpansion E₄) := by
    unfold formExpansion
    rw [ModularForm.qExpansion_neg one_pos (one_mem_strictPeriods_group N ⊥),
      show ⇑f = ⇑((weightTwo N t).mul f₄) from rfl,
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_group N ⊥),
      map_neg, map_mul]
    rfl
  change formExpansion (-f) / formExpansion E₆ = _
  rw [hf, weightTwo_exp _ ht, e4_exp, e6_exp, mul_comm]
  erw [neg_div_neg_eq]
  rfl

end Paper60.Weber
