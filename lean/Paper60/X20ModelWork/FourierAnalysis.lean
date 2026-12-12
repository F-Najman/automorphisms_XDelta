import Paper60.X20ModelWork.FourierCertificate
import Paper60.IndependentWork.EulerQuotient

/-! The Fourier certificate for Yang's cubic on the actual width-one cusp chart of X₁(20). -/

namespace Paper60.X20ModelWork.FourierAnalysis

open Asymptotics Complex Filter Polynomial
open UpperHalfPlane hiding I
open Coordinates FourierCertificate IndependentWork.EulerProductAtCusp
open IndependentWork.X13Hyperelliptic (etaProd)
open IndependentWork.EulerQuotient (evalAt evalAt_continuous evalAt_X eval_isBigO_of_dvd
  eulerProduct_jet_of_cert etaProd_eq_eulerProduct)
open scoped Real Topology

noncomputable section

/-- The Euler product remaining after the powers of the nome cancel. -/
abbrev eulerProduct := IndependentWork.EulerQuotient.eulerProduct 20

@[simp] private theorem evalAt_xJet (q : ℂ) : evalAt q (xJet X) = xJet q := by
  simp only [xJet, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalAt_X]

@[simp] private theorem evalAt_wJet (q : ℂ) : evalAt q (wJet X) = wJet q := by
  simp only [wJet, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, evalAt_X]

@[simp] private theorem evalAt_residual (q : ℂ) (x y : Polynomial ℤ) :
    evalAt q (normalizedResidual X x y) = normalizedResidual q (evalAt q x) (evalAt q y) := by
  simp only [normalizedResidual, map_add, map_sub, map_mul, map_pow, map_ofNat, evalAt_X]

theorem xEuler_jet : Jet 21 (eulerProduct xExponents) xJet 1 := by
  simpa only [evalAt_xJet] using eulerProduct_jet_of_cert 20 21 (by decide) (by decide) xExponents (xJet X) (by
    have h := (evalAt_continuous (xJet X)).continuousAt (x := (0 : ℂ)).tendsto
    simpa [evalAt_xJet, xJet] using h)
    xJet_certificate

theorem wEuler_jet : Jet 21 (eulerProduct wExponents) wJet 1 := by
  simpa only [evalAt_wJet] using eulerProduct_jet_of_cert 20 21 (by decide) (by decide) wExponents (wJet X) (by
    have h := (evalAt_continuous (wJet X)).continuousAt (x := (0 : ℂ)).tendsto
    simpa [evalAt_wJet, wJet] using h)
    wJet_certificate

theorem xCoord_eq_eulerProduct (τ : ℍ) :
    xCoord τ = eulerProduct xExponents (nome τ) / nome τ ^ 4 := by
  rw [xCoord, etaProd_eq_eulerProduct 20 _ _ (-4) (by decide)
    (by norm_num [Fin.sum_univ_succ, xExponents, bernoulliFun_two])]
  simp [zpow_neg, div_eq_mul_inv, mul_comm]

theorem yCoord_eq_eulerProduct (τ : ℍ) :
    yCoord τ = eulerProduct wExponents (nome τ) / nome τ ^ 5 + 1 := by
  rw [yCoord, etaProd_eq_eulerProduct 20 _ _ (-5) (by decide)
    (by norm_num [Fin.sum_univ_succ, wExponents, bernoulliFun_two])]
  simp [zpow_neg, div_eq_mul_inv, mul_comm]

/-- The order-four pole normalization has leading coefficient one. -/
theorem tendsto_xCoord_mul_nome : Tendsto (fun τ : ℍ ↦ xCoord τ * nome τ ^ 4) atImInfty (𝓝 1) := by
  refine ((xEuler_jet.left (by decide)).comp nome_tendsto_zero).congr fun τ ↦ ?_
  have hne : nome τ ≠ 0 := Complex.exp_ne_zero _
  rw [xCoord_eq_eulerProduct, div_mul_cancel₀ _ (pow_ne_zero _ hne)]
  rfl

/-- The order-five pole normalization has leading coefficient one. -/
theorem tendsto_yCoord_mul_nome : Tendsto (fun τ : ℍ ↦ yCoord τ * nome τ ^ 5) atImInfty (𝓝 1) := by
  have hq : Tendsto (fun τ : ℍ ↦ nome τ ^ 5) atImInfty (𝓝 0) := by
    simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0)] using nome_tendsto_zero.pow 5
  have h := ((wEuler_jet.left (by decide)).comp nome_tendsto_zero).add hq
  rw [add_zero] at h
  refine h.congr fun τ ↦ ?_
  have hne : nome τ ≠ 0 := Complex.exp_ne_zero _
  rw [yCoord_eq_eulerProduct, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hne), one_mul]
  rfl

private theorem normalizedResidual_isBigO :
    (fun q : ℂ ↦ normalizedResidual q (eulerProduct xExponents q)
      (eulerProduct wExponents q + q ^ 5)) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ 21) := by
  have hn : 0 < 21 := by decide
  have hq : Jet 21 (fun q ↦ q) (fun q ↦ q) 0 :=
    Jet.refl tendsto_id
  have hc := @Jet.const 21
  have u := xEuler_jet
  have v := wEuler_jet.add (hq.pow hn 5)
  have t₁ := v.pow hn 4
  have t₂ := (hq.mul hn u).mul hn (v.pow hn 3)
  have t₃ := (((hc 2).mul hn (hq.pow hn 2)).mul hn (u.pow hn 2)).mul hn (v.pow hn 2)
  have t₄ := (((hc 3).mul hn (hq.pow hn 6)).mul hn u).mul hn (v.pow hn 2)
  have t₅ := (((hc 2).mul hn (hq.pow hn 3)).mul hn (u.pow hn 3)).mul hn v
  have t₆ := ((hq.pow hn 11).mul hn u).mul hn v
  have t₇ := u.pow hn 5
  have t₈ := (hq.pow hn 4).mul hn (u.pow hn 4)
  have hdiff := (((((((t₁.add t₂).add t₃).sub t₄).sub t₅).add t₆).sub t₇).add t₈).diff
  have hcert := eval_isBigO_of_dvd residual_certificate
  simp only [evalAt_residual, evalAt_xJet, map_add, evalAt_wJet, map_pow, evalAt_X] at hcert
  refine (hdiff.add hcert).congr_left fun q ↦ ?_
  unfold normalizedResidual
  ring

/-- At infinity the actual residual of Yang's equation is bounded by the nome. -/
theorem residual_isBigO :
    (fun τ : ℍ ↦ FourierCertificate.residual (xCoord τ) (yCoord τ)) =O[atImInfty] nome := by
  obtain ⟨C, hC⟩ := (normalizedResidual_isBigO.comp_tendsto nome_tendsto_zero).bound
  apply IsBigO.of_bound C
  filter_upwards [hC] with τ hτ
  have hq : nome τ ≠ 0 := Complex.exp_ne_zero _
  have hx := xCoord_eq_eulerProduct τ
  have hy : yCoord τ = (eulerProduct wExponents (nome τ) + nome τ ^ 5) / nome τ ^ 5 := by
    rw [yCoord_eq_eulerProduct, add_div, div_self (pow_ne_zero _ hq)]
  simp only [Function.comp_apply] at hτ
  rw [normalizedResidual_eq hq, ← hx, ← hy, norm_mul, norm_pow, norm_pow, pow_succ ‖nome τ‖ 20] at hτ
  exact (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hq) 20)).mp (by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hτ)

end

end Paper60.X20ModelWork.FourierAnalysis
