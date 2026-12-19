import Paper60.OpenAILevel16Work.Model
import Paper60.OpenAILevel16Work.QuinticIdentityEuler
import Mathlib.Analysis.Polynomial.Basic

/-! Finite expansion of the actual level-16 Siegel coordinates at infinity. -/

open Asymptotics Filter Polynomial UpperHalfPlane
open Paper60.IndependentWork.X13Hyperelliptic (etaProd siegelProd row coe_scale)
open Paper60.IndependentWork.X16Hyperelliptic (f16)
open Paper60.OpenAILevel16Work.Model
open scoped Topology

noncomputable section

namespace Paper60.OpenAILevel16Work.QuinticIdentity

/-- The order-ten polynomial of the `x` coordinate at infinity. -/
def xJet {R : Type*} [Ring R] (q : R) : R :=
  -1 + 2 * q - 2 * q ^ 2 + 2 * q ^ 4 - 4 * q ^ 5 + 4 * q ^ 6 - 6 * q ^ 8 +
    10 * q ^ 9 - 8 * q ^ 10

/-- The order-ten polynomial of the `y` coordinate at infinity. -/
def yJet {R : Type*} [Ring R] (q : R) : R :=
  2 - 4 * q + 4 * q ^ 2 + 4 * q ^ 3 - 20 * q ^ 4 + 36 * q ^ 5 - 28 * q ^ 6 -
    24 * q ^ 7 + 108 * q ^ 8 - 168 * q ^ 9 + 116 * q ^ 10

private def prefactorProduct {R : Type*} [CommRing R] (e : Fin 8 → ℤ) (q : R) : R :=
  ∏ i : Fin 8, leadingFactors (i.val + 1) q ^ (e i).toNat

private theorem dvd11_of_finCheck {p : Polynomial ℤ}
    (h : ∀ i : Fin 11, p.coeff i.val = 0) : X ^ 11 ∣ p :=
  Polynomial.X_pow_dvd_iff.mpr fun n hn ↦ h ⟨n, hn⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem xJet_cert : X ^ 11 ∣ -prefactorProduct mx (X : Polynomial ℤ) -
    xJet X * prefactorProduct (fun i ↦ -mx i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, mx, xJet, leadingFactors, IndependentWork.EulerProductAtCusp.leadingFactors]
  apply dvd11_of_finCheck
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem yJet_cert : X ^ 11 ∣ 2 * prefactorProduct my (X : Polynomial ℤ) -
    yJet X * prefactorProduct (fun i ↦ -my i) X := by
  unfold prefactorProduct
  norm_num [Fin.prod_univ_succ, my, yJet, leadingFactors, IndependentWork.EulerProductAtCusp.leadingFactors]
  apply dvd11_of_finCheck
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

private def residual {R : Type*} [Ring R] (x y : R) : R :=
  y ^ 2 - x * (x ^ 2 + 1) * (x ^ 2 + 2 * x - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem residual_cert : X ^ 11 ∣ residual (xJet (X : Polynomial ℤ)) (yJet X) := by
  apply dvd11_of_finCheck
  simp only [xJet, yJet, residual]
  ring_nf
  intro i
  fin_cases i <;> norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_neg]

private def evalAt (q : ℂ) : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) q

private theorem evalAt_continuous (p : Polynomial ℤ) : Continuous fun q : ℂ ↦ evalAt q p := by
  change Continuous fun q : ℂ ↦ Polynomial.eval₂ (Int.castRingHom ℂ) q p
  simpa only [Polynomial.eval_map] using (p.map (Int.castRingHom ℂ)).continuous

@[simp] private theorem evalAt_X (q : ℂ) : evalAt q X = q := by
  simp [evalAt]

@[simp] private theorem evalAt_prefactorProduct (q : ℂ) (e : Fin 8 → ℤ) :
    evalAt q (prefactorProduct e X) = prefactorProduct e q := by
  simp [prefactorProduct, leadingFactors, IndependentWork.EulerProductAtCusp.leadingFactors]

@[simp] private theorem evalAt_xJet (q : ℂ) : evalAt q (xJet X) = xJet q := by
  simp only [xJet, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, evalAt_X]

@[simp] private theorem evalAt_yJet (q : ℂ) : evalAt q (yJet X) = yJet q := by
  simp only [yJet, map_add, map_sub, map_mul, map_pow, map_ofNat, evalAt_X]

@[simp] private theorem evalAt_residual (q : ℂ) (x y : Polynomial ℤ) :
    evalAt q (residual x y) = residual (evalAt q x) (evalAt q y) := by
  simp only [residual, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

private theorem eval_isBigO_of_dvd {p : Polynomial ℤ} (h : X ^ 11 ∣ p) :
    (fun q : ℂ ↦ evalAt q p) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ 11) := by
  obtain ⟨r, hr⟩ := h
  refine ((isBigO_refl (fun q : ℂ ↦ q ^ 11) (𝓝 0)).mul
    ((evalAt_continuous r).continuousAt.tendsto.isBigO_one ℂ)).congr
      (fun q ↦ ?_) (fun q ↦ mul_one _)
  simp [hr]

private theorem prefactorProduct_tendsto (e : Fin 8 → ℤ) :
    Tendsto (fun q : ℂ ↦ prefactorProduct e q) (𝓝 0) (𝓝 1) := by
  have h := Jet.prod Finset.univ (f := fun (i : Fin 8) q ↦ eulerFactors (i.val + 1) q ^ (e i).toNat)
    (a := fun _ ↦ 1) (fun i _ ↦ by
      simpa only [one_pow] using (eulerFactors_jet (i.val + 1) (by omega) (by omega)).pow (e i).toNat)
  simpa only [prefactorProduct, Finset.prod_const_one] using h.right

private theorem eulerProduct_jet (e : Fin 8 → ℤ) :
    Jet (eulerProduct e) (fun q ↦ prefactorProduct e q / prefactorProduct (fun i ↦ -e i) q) 1 := by
  have h := Jet.prod Finset.univ (f := fun (i : Fin 8) q ↦ eulerFactors (i.val + 1) q ^ e i)
    (a := fun _ ↦ 1) (fun i _ ↦ by
      simpa only [one_zpow] using (eulerFactors_jet (i.val + 1) (by omega) (by omega)).zpow one_ne_zero (e i))
  have ht : Tendsto (fun q : ℂ ↦ prefactorProduct e q / prefactorProduct (fun i ↦ -e i) q)
      (𝓝 0) (𝓝 (1 / 1)) :=
    (prefactorProduct_tendsto e).div (prefactorProduct_tendsto (fun i ↦ -e i)) one_ne_zero
  refine ⟨by simpa only [div_one] using ht, ?_⟩
  refine h.diff.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  have hq₁ : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  have hf (i : Fin 8) : leadingFactors (i.val + 1) q ≠ 0 := by
    exact mul_ne_zero (TauCeti.one_sub_pow_ne_zero hq₁ (by omega))
      (TauCeti.one_sub_pow_ne_zero hq₁ (by omega))
  change (eulerProduct e q - ∏ i : Fin 8, leadingFactors (i.val + 1) q ^ e i) =
    eulerProduct e q - prefactorProduct e q / prefactorProduct (fun i ↦ -e i) q
  apply congrArg (fun w : ℂ ↦ eulerProduct e q - w)
  unfold prefactorProduct
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  conv_lhs => rw [← (e i).toNat_sub_toNat_neg, zpow_sub₀ (hf i), zpow_natCast, zpow_natCast]

private theorem ratio_jet_of_cert (e : Fin 8 → ℤ) (c : ℤ) (p : Polynomial ℤ)
    (hp : Tendsto (fun q : ℂ ↦ evalAt q p) (𝓝 0) (𝓝 (c : ℂ)))
    (h : X ^ 11 ∣ (c : Polynomial ℤ) * prefactorProduct e X -
      p * prefactorProduct (fun i ↦ -e i) X) :
    Jet (fun q ↦ (c : ℂ) * eulerProduct e q) (fun q ↦ evalAt q p) c := by
  have h₁ := (Jet.const (c : ℂ)).mul (eulerProduct_jet e)
  have h₁' : Jet (fun q ↦ (c : ℂ) * eulerProduct e q)
      (fun q ↦ (c : ℂ) * (prefactorProduct e q / prefactorProduct (fun i ↦ -e i) q)) (c : ℂ) := by
    simpa only [mul_one] using h₁
  refine h₁'.trans ⟨hp, ?_⟩
  have h₂ := (eval_isBigO_of_dvd h).mul
    (((prefactorProduct_tendsto (fun i ↦ -e i)).inv₀ one_ne_zero).isBigO_one ℂ)
  refine (h₂.congr_right (fun q ↦ mul_one _)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [(prefactorProduct_tendsto (fun i ↦ -e i)).eventually_ne one_ne_zero] with q hq
  simp only [map_sub, map_mul, map_intCast, evalAt_prefactorProduct]
  field_simp [hq]

private theorem xCoordinate_jet : Jet (fun q ↦ (-1 : ℂ) * eulerProduct mx q) xJet (-1) := by
  have h : Continuous (fun q : ℂ ↦ xJet q) := by
    simpa only [evalAt_xJet] using evalAt_continuous (xJet X)
  have hz : xJet (0 : ℂ) = -1 := by norm_num [xJet]
  have ht : Tendsto (fun q : ℂ ↦ xJet q) (𝓝 0) (𝓝 (-1)) := by
    rw [← hz]
    exact h.continuousAt
  simpa only [evalAt_xJet, Int.cast_neg, Int.cast_one] using
    ratio_jet_of_cert mx (-1) (xJet X) (by simpa only [evalAt_xJet, Int.cast_neg, Int.cast_one] using ht)
      (by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using xJet_cert)

private theorem yCoordinate_jet : Jet (fun q ↦ (2 : ℂ) * eulerProduct my q) yJet 2 := by
  have h : Continuous (fun q : ℂ ↦ yJet q) := by
    simpa only [evalAt_yJet] using evalAt_continuous (yJet X)
  have hz : yJet (0 : ℂ) = 2 := by norm_num [yJet]
  have ht : Tendsto (fun q : ℂ ↦ yJet q) (𝓝 0) (𝓝 2) := by
    rw [← hz]
    exact h.continuousAt
  simpa only [evalAt_yJet, Int.cast_ofNat] using
    ratio_jet_of_cert my 2 (yJet X) (by simpa only [evalAt_yJet, Int.cast_ofNat] using ht)
      (by simpa only [Int.cast_ofNat] using yJet_cert)

private theorem etaProd_eq_eulerProduct (e : Fin 8 → ℤ) (τ : ℍ)
    (hs : ∑ i : Fin 8, e i = 0)
    (hb : ∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / 16) = 0) :
    etaProd 16 Finset.univ idx16 e τ = eulerProduct e (nome τ) := by
  rw [← siegel_product_eq_eulerProduct e τ hs hb]
  unfold etaProd siegelProd
  apply Finset.prod_congr rfl
  intro i _
  rw [coe_scale, show ((16 : ℕ) : ℂ) = 16 by norm_num]
  congr 2
  ext j
  fin_cases j <;> simp [row, idx16]

private theorem x_q (τ : ℍ) : x16 τ = (-1 : ℂ) * eulerProduct mx (nome τ) := by
  rw [x16, etaProd_eq_eulerProduct mx τ (by decide) (by
    norm_num [Fin.sum_univ_succ, mx, bernoulliFun_two])]
  simp

private theorem y_q (τ : ℍ) : y16 τ = (2 : ℂ) * eulerProduct my (nome τ) := by
  rw [y16, etaProd_eq_eulerProduct my τ (by decide) (by
    norm_num [Fin.sum_univ_succ, my, bernoulliFun_two])]

/-- The difference between the two sides of the level-16 quintic has no term of degree below
`11` in the width-one parameter at infinity. -/
theorem residual_isBigO : (fun τ : ℍ ↦ y16 τ ^ 2 - f16 (x16 τ)) =O[atImInfty]
    (fun τ ↦ nome τ ^ 11) := by
  have hx := xCoordinate_jet
  have hy := yCoordinate_jet
  have h := (hy.pow 2).sub ((hx.mul ((hx.pow 2).add (Jet.const 1))).mul
    (((hx.pow 2).add ((Jet.const 2).mul hx)).sub (Jet.const 1)))
  have h₀ : (fun q : ℂ ↦ residual (xJet q) (yJet q)) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ 11) := by
    simpa only [evalAt_residual, evalAt_xJet, evalAt_yJet] using eval_isBigO_of_dvd residual_cert
  have h₁ : (fun q ↦ residual ((-1 : ℂ) * eulerProduct mx q) ((2 : ℂ) * eulerProduct my q))
      =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ 11) :=
    (h.diff.add h₀).congr_left (fun q ↦ show
      residual ((-1 : ℂ) * eulerProduct mx q) ((2 : ℂ) * eulerProduct my q) -
        residual (xJet q) (yJet q) + residual (xJet q) (yJet q) = _ by ring)
  simpa only [Function.comp_def, residual, f16, x_q, y_q] using h₁.comp_tendsto nome_tendsto_zero

end Paper60.OpenAILevel16Work.QuinticIdentity
