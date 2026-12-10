import Paper60.NextCountsWork.L24Rel
import Paper60.NextCountsWork.L24Lin
import Paper60.Level63CuspRatios

/-! # The plane quartic model on the actual curve `X_Δ(24)` (Table 1, row 1)

The eta quotients `f₀, g₁, g₂` do not vanish on `ℍ`, so the ratios `f / g₁` of weight-two cusp
forms descend to meromorphic functions on `X24 = Analytic.Curve (gammaDelta 24 Δ)`
(`Analytic.ratioOnCurve`).  With `rX = f₀/g₁`, `rS = (g₁ + (1+i)g₂)/g₁`,
`rT = (g₁ + (1−i)g₂)/g₁`, the weight-eight relation of `L24Rel.lean` gives
`GP(rX, rS, rT) = 0` in the function field `K24`, and `x = rX/rT`, `y = rS/rT` satisfy
`GP(x, y, 1) = 0` with `x` transcendental (`model24`).  Non-constancy of `x` is read off from
the `q¹, q²` coefficients of `f₀, g₁, g₂` (`L24Jets.lean`). -/

namespace Paper60.L24

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MvPolynomial
open scoped UpperHalfPlane

noncomputable section

abbrev X24 := Analytic.Curve H24

/-- The meromorphic function field of the actual curve `X_Δ(24)`. -/
abbrev K24 := MeromorphicFunction X24

theorem eta_ne_zero (i : Fin 3) (τ : ℍ) : etaCuspForm i τ ≠ 0 := by
  rw [show etaCuspForm i τ = TauCeti.ModularForm.etaQuotient 24 (etaExponent i) τ by rfl]
  exact TauCeti.ModularForm.etaQuotient_ne_zero 24 (etaExponent i) τ.im_pos

/-- Division by `g₁`, on the actual curve. -/
def rat (f : CuspForm G24 2) : K24 := Analytic.ratioOnCurve f (etaCuspForm 1) (eta_ne_zero 1)

abbrev pt (τ : ℍ) : X24 := ofQuotient (Quotient.mk _ τ)

theorem rat_apply (f : CuspForm G24 2) (τ : ℍ) :
    rat f (pt τ) = ((f τ / etaCuspForm 1 τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ (eta_ne_zero 1) τ

theorem ext_onInterior {F G : K24}
    (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

theorem alg_apply (c : ℂ) (z : X24) : algebraMap ℂ K24 c z = (c : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) z

/-- The two linear forms `s = g₁ + (1+i) g₂` and `t = g₁ + (1−i) g₂`. -/
def sF : CuspForm G24 2 := etaCuspForm 1 + (1 + Complex.I) • etaCuspForm 2
def tF : CuspForm G24 2 := etaCuspForm 1 + (1 - Complex.I) • etaCuspForm 2

def rX : K24 := rat (etaCuspForm 0)
def rS : K24 := rat sF
def rT : K24 := rat tF

theorem sF_apply (τ : ℍ) : sF τ = etaCuspForm 1 τ + (1 + Complex.I) * etaCuspForm 2 τ := rfl
theorem tF_apply (τ : ℍ) : tF τ = etaCuspForm 1 τ + (1 - Complex.I) * etaCuspForm 2 τ := rfl

/-- **The quartic relation in the function field of the actual curve**:
`4 rX⁴ + i rS⁴ = 4 rX² rS rT + i rT⁴`. -/
theorem rel_field :
    algebraMap ℂ K24 4 * rX ^ 4 + algebraMap ℂ K24 Complex.I * rS ^ 4 =
      algebraMap ℂ K24 4 * rX ^ 2 * rS * rT + algebraMap ℂ K24 Complex.I * rT ^ 4 := by
  apply ext_onInterior
  intro τ
  have hx := rat_apply (etaCuspForm 0) τ
  have hs := rat_apply sF τ
  have ht := rat_apply tF τ
  change rX (pt τ) = _ at hx
  change rS (pt τ) = _ at hs
  change rT (pt τ) = _ at ht
  rw [MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
        (MeromorphicFunction.pow_apply_of_eq_coe hx 4))
      (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
        (MeromorphicFunction.pow_apply_of_eq_coe hs 4)),
    MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.mul_apply_of_eq_coe
        (MeromorphicFunction.mul_apply_of_eq_coe
          (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
            (MeromorphicFunction.pow_apply_of_eq_coe hx 2)) hs) ht)
      (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
        (MeromorphicFunction.pow_apply_of_eq_coe ht 4)),
    OnePoint.coe_eq_coe]
  have hg := Gq_values τ
  have h1 := eta_ne_zero 1 τ
  rw [sF_apply, tF_apply]
  simp only [Gq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  field_simp
  linear_combination hg

/-! ### Non-constancy, from the `q¹, q²` coefficients -/

/-- Pointwise proportionality of descended ratios gives proportional cusp forms. -/
theorem forms_of_ratio {f g : CuspForm G24 2} (κ : ℂ)
    (h : rat f = algebraMap ℂ K24 κ * rat g) : ∀ τ, f τ = κ * g τ := by
  intro τ
  have h1 := congrFun (congrArg DFunLike.coe h) (pt τ)
  rw [rat_apply, MeromorphicFunction.mul_apply_of_eq_coe (alg_apply κ _) (rat_apply g τ),
    OnePoint.coe_eq_coe] at h1
  have hD := eta_ne_zero 1 τ
  field_simp at h1
  linear_combination h1

theorem jets_small : jets 0 1 = 1 ∧ jets 0 2 = 0 ∧ jets 1 1 = 1 ∧ jets 1 2 = -2 ∧
    jets 2 1 = 0 ∧ jets 2 2 = 1 := by
  decide

/-- A linear relation `a f₀ + b g₁ + d g₂ = 0` on `ℍ` forces `a + b = 0` (`q¹`) and
`d − 2b = 0` (`q²`). -/
theorem lin_rel (a b d : ℂ)
    (h : ∀ τ, a * etaCuspForm 0 τ + b * etaCuspForm 1 τ + d * etaCuspForm 2 τ = 0) :
    a + b = 0 ∧ d - 2 * b = 0 := by
  have hpos := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G24)
  have hperiod := G24.strictWidthInfty_mem_strictPeriods
  let Q := TauCeti.ModularForm.qExpansionLinearMap hpos hperiod (2 : ℤ)
  have hF : a • F 0 + b • F 1 + d • F 2 = 0 := by
    refine ModularForm.ext fun τ => ?_
    rw [ModularForm.add_apply, ModularForm.add_apply, ModularForm.smul_apply,
      ModularForm.smul_apply, ModularForm.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact h τ
  have hQ : ∀ (i : Fin 3) (n : ℕ), n < 65 → PowerSeries.coeff n (Q (F i)) = (jets i n : ℂ) :=
    fun i n hn => tab_F i n hn
  have e := congrArg Q hF
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero] at e
  have e1 := congrArg (PowerSeries.coeff 1) e
  have e2 := congrArg (PowerSeries.coeff 2) e
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1 e2
  rw [hQ 0 1 (by norm_num), hQ 1 1 (by norm_num), hQ 2 1 (by norm_num)] at e1
  rw [hQ 0 2 (by norm_num), hQ 1 2 (by norm_num), hQ 2 2 (by norm_num)] at e2
  obtain ⟨j01, j02, j11, j12, j21, j22⟩ := jets_small
  rw [j01, j11, j21] at e1
  rw [j02, j12, j22] at e2
  push_cast at e1 e2
  exact ⟨by linear_combination e1, by linear_combination e2⟩

theorem rS_ne_zero : rS ≠ 0 := by
  intro h0
  have h := forms_of_ratio (f := sF) (g := etaCuspForm 0) 0 (by rw [map_zero, zero_mul]; exact h0)
  have := (lin_rel 0 1 (1 + Complex.I) fun τ => by
    have := h τ; rw [sF_apply] at this; linear_combination this).1
  norm_num at this

theorem rT_ne_zero : rT ≠ 0 := by
  intro h0
  have h := forms_of_ratio (f := tF) (g := etaCuspForm 0) 0 (by rw [map_zero, zero_mul]; exact h0)
  have := (lin_rel 0 1 (1 - Complex.I) fun τ => by
    have := h τ; rw [tF_apply] at this; linear_combination this).1
  norm_num at this

/-- `x = f₀ / (g₁ + (1−i) g₂)` is not constant. -/
theorem x_nonconst : rX / rT ∉ Set.range (algebraMap ℂ K24) := by
  rintro ⟨κ, hκ⟩
  have h := forms_of_ratio (f := etaCuspForm 0) (g := tF) κ (by
    change rX = _ * rT
    rw [hκ, div_mul_cancel₀ _ rT_ne_zero])
  obtain ⟨h1, h2⟩ := lin_rel 1 (-κ) (-κ * (1 - Complex.I)) fun τ => by
    have := h τ; rw [tF_apply] at this; linear_combination this
  have hκ1 : κ = 1 := by linear_combination -h1
  rw [hκ1] at h2
  have := congrArg Complex.im h2
  simp at this

theorem transcendental_of_not_mem_range {x : K24}
    (hx : x ∉ Set.range (algebraMap ℂ K24)) : Transcendental ℂ x := by
  intro halg
  apply hx
  have hint : IsIntegral ℂ x := halg.isIntegral
  have : IsIntegrallyClosedIn ℂ K24 := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  exact ⟨c, hc⟩

/-- **The plane quartic model on the actual curve `X_Δ(24)`**: `x = f₀/(g₁+(1−i)g₂)` and
`y = (g₁+(1+i)g₂)/(g₁+(1−i)g₂)` are nonzero elements of the meromorphic function field, `x` is
transcendental, and `GP(x, y, 1) = 4x⁴ − 4x²y + i(y⁴ − 1) = 0`. -/
theorem model24 : Transcendental ℂ (rX / rT) ∧ aeval ![rX / rT, rS / rT, 1] GP = 0 ∧
    rX / rT ≠ 0 ∧ rS / rT ≠ 0 := by
  have htr := transcendental_of_not_mem_range x_nonconst
  refine ⟨htr, ?_, fun h0 => x_nonconst ⟨0, by rw [h0, map_zero]⟩,
    div_ne_zero rS_ne_zero rT_ne_zero⟩
  have hr := rel_field
  have hT := rT_ne_zero
  rw [aeval_GP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp
  linear_combination hr

end

end Paper60.L24

#print axioms Paper60.L24.rel_field
#print axioms Paper60.L24.x_nonconst
#print axioms Paper60.L24.model24
