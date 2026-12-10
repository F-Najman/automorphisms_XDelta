import Paper60.NextCountsWork.L24BRel
import Paper60.NextCountsWork.L24BLin
import Paper60.Level63CuspRatios

/-! # The plane quartic model on the actual curve `X_Δ(24)`, `Δ = ⟨-1, 23, 5⟩` (Table 1, row 2)

Fix `r, μ ∈ ℂ` with `r² = 3` and `μ⁴ = 2 + r` (so `μ⁻¹ = μ³(2 − r)`).  With
`s = μ (h₁ + (1−r) h₂)` and `t = μ³(2−r) (h₁ + (1+r) h₂)`, the weight-eight relation
`RB(f₀, h₁, h₂) = 0` of `L24BRel` becomes `G₂(f₀, s, t) = 12 · RB(f₀, h₁, h₂) = 0`
(`key_identity`).  The eta quotient `h₁` does not vanish on `ℍ`, so `rX = f₀/h₁`, `rS = s/h₁`,
`rT = t/h₁` are meromorphic functions on `X24 = Analytic.Curve (gammaDelta 24 Δ)`, and
`x = rX/rT`, `y = rS/rT` satisfy `G₂(x, y, 1) = 0` with `x` transcendental (`model24`). -/

namespace Paper60.L24B

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MvPolynomial
open scoped UpperHalfPlane

noncomputable section

/-- A square root of `3`. -/
def r3 : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq (3 : ℂ) (by norm_num : 0 < 2))

theorem r3_sq : r3 ^ 2 = 3 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (3 : ℂ) (by norm_num : 0 < 2))

/-- A fourth root of `2 + r3`. -/
def mu : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq (2 + r3) (by norm_num : 0 < 4))

theorem mu_pow : mu ^ 4 = 2 + r3 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (2 + r3) (by norm_num : 0 < 4))

theorem mu_ne_zero : mu ≠ 0 := by
  intro h
  have h1 := mu_pow
  rw [h] at h1
  have : r3 = -2 := by linear_combination -h1
  have h2 := r3_sq
  rw [this] at h2
  norm_num at h2

/-- The scalar `μ⁻¹ = μ³(2 − r)`. -/
def nu : ℂ := mu ^ 3 * (2 - r3)

theorem nu_ne_zero : nu ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero 3 mu_ne_zero) fun h => ?_
  have : r3 = 2 := by linear_combination -h
  have h2 := r3_sq
  rw [this] at h2
  norm_num at h2

/-- **The change of coordinates**: `G₂(X, μ(Y + (1−r)Z), ν(Y + (1+r)Z)) = 12 · RB(X, Y, Z)`. -/
theorem key_identity (X Y Z : ℂ) :
    Gq ![X, mu * (Y + (1 - r3) * Z), nu * (Y + (1 + r3) * Z)] =
      12 * (X ^ 4 - X ^ 2 * Y ^ 2 - 2 * X ^ 2 * Y * Z + 2 * X ^ 2 * Z ^ 2 + 2 * Y ^ 3 * Z -
        2 * Y ^ 2 * Z ^ 2 - 4 * Y * Z ^ 3) := by
  have hr := r3_sq
  have hm := mu_pow
  simp only [Gq, nu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize r3 = r at hr hm ⊢
  generalize mu = m at hm ⊢
  grind

abbrev X24 := Analytic.Curve H24

/-- The meromorphic function field of the actual curve `X_Δ(24)`. -/
abbrev K24 := MeromorphicFunction X24

theorem eta_ne_zero (i : Fin 3) (τ : ℍ) : etaCuspForm i τ ≠ 0 := by
  rw [show etaCuspForm i τ = TauCeti.ModularForm.etaQuotient 24 (etaExponent i) τ by rfl]
  exact TauCeti.ModularForm.etaQuotient_ne_zero 24 (etaExponent i) τ.im_pos

/-- Division by `h₁`, on the actual curve. -/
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

/-- The two linear forms `s = μ(h₁ + (1−r)h₂)` and `t = ν(h₁ + (1+r)h₂)`. -/
def sF : CuspForm G24 2 := mu • (etaCuspForm 1 + (1 - r3) • etaCuspForm 2)
def tF : CuspForm G24 2 := nu • (etaCuspForm 1 + (1 + r3) • etaCuspForm 2)

def rX : K24 := rat (etaCuspForm 0)
def rS : K24 := rat sF
def rT : K24 := rat tF

theorem sF_apply (τ : ℍ) : sF τ = mu * (etaCuspForm 1 τ + (1 - r3) * etaCuspForm 2 τ) := rfl
theorem tF_apply (τ : ℍ) : tF τ = nu * (etaCuspForm 1 τ + (1 + r3) * etaCuspForm 2 τ) := rfl

theorem G2_values (τ : ℍ) : Gq ![etaCuspForm 0 τ, sF τ, tF τ] = 0 := by
  rw [sF_apply, tF_apply, key_identity]
  have h := relation_values τ
  simp only at h
  rw [h, mul_zero]

/-- **The quartic relation in the function field of the actual curve**:
`12 rX⁴ + 4 rS² rT² = 12 rX² rS rT + rS⁴ + rT⁴`. -/
theorem rel_field :
    algebraMap ℂ K24 12 * rX ^ 4 + algebraMap ℂ K24 4 * (rS ^ 2 * rT ^ 2) =
      algebraMap ℂ K24 12 * rX ^ 2 * rS * rT + rS ^ 4 + rT ^ 4 := by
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
        (MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.pow_apply_of_eq_coe hs 2)
          (MeromorphicFunction.pow_apply_of_eq_coe ht 2))),
    MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.add_apply_of_eq_coe
        (MeromorphicFunction.mul_apply_of_eq_coe
          (MeromorphicFunction.mul_apply_of_eq_coe
            (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
              (MeromorphicFunction.pow_apply_of_eq_coe hx 2)) hs) ht)
        (MeromorphicFunction.pow_apply_of_eq_coe hs 4))
      (MeromorphicFunction.pow_apply_of_eq_coe ht 4),
    OnePoint.coe_eq_coe]
  have hg := G2_values τ
  simp only [Gq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have h1 := eta_ne_zero 1 τ
  generalize etaCuspForm 0 τ = X at hg ⊢
  generalize sF τ = S at hg ⊢
  generalize tF τ = T at hg ⊢
  generalize etaCuspForm 1 τ = D at h1 ⊢
  have e : 12 * (X / D) ^ 4 + 4 * ((S / D) ^ 2 * (T / D) ^ 2) -
      (12 * (X / D) ^ 2 * (S / D) * (T / D) + (S / D) ^ 4 + (T / D) ^ 4) =
      (12 * X ^ 4 - 12 * X ^ 2 * S * T + 4 * S ^ 2 * T ^ 2 - S ^ 4 - T ^ 4) / D ^ 4 := by
    field_simp
    ring
  rw [hg, zero_div] at e
  linear_combination e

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

theorem jets_small : jets 0 1 = 1 ∧ jets 0 2 = 0 ∧ jets 1 1 = 1 ∧ jets 1 2 = 0 ∧
    jets 2 1 = 0 ∧ jets 2 2 = 1 := by
  decide

/-- A linear relation `a f₀ + b h₁ + d h₂ = 0` on `ℍ` forces `a + b = 0` (`q¹`) and
`d = 0` (`q²`). -/
theorem lin_rel (a b d : ℂ)
    (h : ∀ τ, a * etaCuspForm 0 τ + b * etaCuspForm 1 τ + d * etaCuspForm 2 τ = 0) :
    a + b = 0 ∧ d = 0 := by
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
  have := (lin_rel 0 mu (mu * (1 - r3)) fun τ => by
    have := h τ; rw [sF_apply] at this; linear_combination this).1
  exact mu_ne_zero (by linear_combination this)

theorem rT_ne_zero : rT ≠ 0 := by
  intro h0
  have h := forms_of_ratio (f := tF) (g := etaCuspForm 0) 0 (by rw [map_zero, zero_mul]; exact h0)
  have := (lin_rel 0 nu (nu * (1 + r3)) fun τ => by
    have := h τ; rw [tF_apply] at this; linear_combination this).1
  exact nu_ne_zero (by linear_combination this)

/-- `x = f₀ / (ν(h₁ + (1+r) h₂))` is not constant. -/
theorem x_nonconst : rX / rT ∉ Set.range (algebraMap ℂ K24) := by
  rintro ⟨κ, hκ⟩
  have h := forms_of_ratio (f := etaCuspForm 0) (g := tF) κ (by
    change rX = _ * rT
    rw [hκ, div_mul_cancel₀ _ rT_ne_zero])
  obtain ⟨h1, h2⟩ := lin_rel 1 (-κ * nu) (-κ * nu * (1 + r3)) fun τ => by
    have := h τ; rw [tF_apply] at this; linear_combination this
  have hk : κ * nu = 1 := by linear_combination -h1
  have hr : r3 = -1 := by linear_combination -h2 - (1 + r3) * hk
  have h3 := r3_sq
  rw [hr] at h3
  norm_num at h3

theorem transcendental_of_not_mem_range {x : K24}
    (hx : x ∉ Set.range (algebraMap ℂ K24)) : Transcendental ℂ x := by
  intro halg
  apply hx
  have hint : IsIntegral ℂ x := halg.isIntegral
  have : IsIntegrallyClosedIn ℂ K24 := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  exact ⟨c, hc⟩

/-- **The plane quartic model on the actual curve `X_Δ(24)`**: `x = rX/rT` and `y = rS/rT` are
nonzero elements of the meromorphic function field, `x` is transcendental, and
`G₂(x, y, 1) = 12x⁴ − 12x²y + 4y² − y⁴ − 1 = 0`. -/
theorem model24 : Transcendental ℂ (rX / rT) ∧ aeval ![rX / rT, rS / rT, 1] G2P = 0 ∧
    rX / rT ≠ 0 ∧ rS / rT ≠ 0 := by
  have htr := transcendental_of_not_mem_range x_nonconst
  refine ⟨htr, ?_, fun h0 => x_nonconst ⟨0, by rw [h0, map_zero]⟩,
    div_ne_zero rS_ne_zero rT_ne_zero⟩
  have hr := rel_field
  rw [map_ofNat, map_ofNat] at hr
  have hT := rT_ne_zero
  rw [aeval_G2P]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp
  linear_combination hr

end

end Paper60.L24B

#print axioms Paper60.L24B.key_identity
#print axioms Paper60.L24B.rel_field
#print axioms Paper60.L24B.x_nonconst
#print axioms Paper60.L24B.model24
