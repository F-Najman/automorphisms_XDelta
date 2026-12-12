import Paper60.X18ModelWork.FourierCertificate
import Paper60.IndependentWork.EulerQuotient

/-! The Fourier certificate for Yang's cubic on the actual width-one cusp chart of X₁(18). -/

namespace Paper60.X18ModelWork.FourierAnalysis

open Asymptotics Complex Filter Polynomial
open UpperHalfPlane hiding I
open Coordinates FourierCertificate IndependentWork.EulerProductAtCusp
open IndependentWork.X13Hyperelliptic (etaProd)
open IndependentWork.EulerQuotient (evalAt evalAt_continuous evalAt_X eval_isBigO_of_dvd)
open scoped Real Topology

noncomputable section

/-- The Euler product remaining after the powers of the nome cancel. -/
abbrev eulerProduct := IndependentWork.EulerQuotient.eulerProduct 18

@[simp] private theorem evalAt_xJet (q : ℂ) : evalAt q (xJet X) = xJet q := by
  simp only [xJet, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalAt_X]

@[simp] private theorem evalAt_wJet (q : ℂ) : evalAt q (wJet X) = wJet q := by
  simp only [wJet, map_add, map_mul, map_pow, map_one, map_ofNat, evalAt_X]

@[simp] private theorem evalAt_residual (q : ℂ) (x y : Polynomial ℤ) :
    evalAt q (normalizedResidual X x y) = normalizedResidual q (evalAt q x) (evalAt q y) := by
  simp only [normalizedResidual, map_add, map_sub, map_mul, map_pow, map_ofNat, evalAt_X]

private theorem eulerProduct_jet_of_cert (e : Fin 9 → ℤ) (p : Polynomial ℤ)
    (hp : Tendsto (fun q : ℂ ↦ evalAt q p) (𝓝 0) (𝓝 1))
    (h : X ^ 13 ∣ prefactorProduct e X - p * prefactorProduct (fun i ↦ -e i) X) :
    Jet 13 (eulerProduct e) (fun q ↦ evalAt q p) 1 :=
  IndependentWork.EulerQuotient.eulerProduct_jet_of_cert 18 13 (by decide) (by decide) e p hp h

theorem xEuler_jet : Jet 13 (eulerProduct xExponents) xJet 1 := by
  simpa only [evalAt_xJet] using eulerProduct_jet_of_cert xExponents (xJet X) (by
    have h := (evalAt_continuous (xJet X)).continuousAt (x := (0 : ℂ)).tendsto
    simpa [evalAt_xJet, xJet] using h)
    xJet_certificate

theorem wEuler_jet : Jet 13 (eulerProduct wExponents) wJet 1 := by
  simpa only [evalAt_wJet] using eulerProduct_jet_of_cert wExponents (wJet X) (by
    have h := (evalAt_continuous (wJet X)).continuousAt (x := (0 : ℂ)).tendsto
    simpa [evalAt_wJet, wJet] using h)
    wJet_certificate

private theorem etaProd_eq_eulerProduct (e : Fin 9 → ℤ) (τ : ℍ) (k : ℤ)
    (hs : ∑ i : Fin 9, e i = 0)
    (hb : 18 * (∑ i : Fin 9, (e i : ℝ) *
      bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / 18)) = 2 * k) :
    etaProd 18 Finset.univ etaIndex e τ = nome τ ^ k * eulerProduct e (nome τ) :=
  IndependentWork.EulerQuotient.etaProd_eq_eulerProduct 18 e τ k hs hb

theorem xCoord_eq_eulerProduct (τ : ℍ) :
    xCoord τ = eulerProduct xExponents (nome τ) / nome τ ^ 3 := by
  rw [xCoord, etaProd_eq_eulerProduct _ _ (-3) (by decide)
    (by norm_num [Fin.sum_univ_succ, xExponents, bernoulliFun_two])]
  simp [zpow_neg, div_eq_mul_inv, mul_comm]

theorem yCoord_eq_eulerProduct (τ : ℍ) :
    yCoord τ = eulerProduct wExponents (nome τ) / nome τ ^ 4 - 1 := by
  rw [yCoord, etaProd_eq_eulerProduct _ _ (-4) (by decide)
    (by norm_num [Fin.sum_univ_succ, wExponents, bernoulliFun_two])]
  simp [zpow_neg, div_eq_mul_inv, mul_comm]

/-- The order-three pole normalization has leading coefficient one. -/
theorem tendsto_xCoord_mul_nome : Tendsto (fun τ : ℍ ↦ xCoord τ * nome τ ^ 3) atImInfty (𝓝 1) := by
  refine ((xEuler_jet.left (by decide)).comp nome_tendsto_zero).congr fun τ ↦ ?_
  have hne : nome τ ≠ 0 := Complex.exp_ne_zero _
  rw [xCoord_eq_eulerProduct, div_mul_cancel₀ _ (pow_ne_zero _ hne)]
  rfl

/-- The order-four pole normalization has leading coefficient one. -/
theorem tendsto_yCoord_mul_nome : Tendsto (fun τ : ℍ ↦ yCoord τ * nome τ ^ 4) atImInfty (𝓝 1) := by
  have hq : Tendsto (fun τ : ℍ ↦ nome τ ^ 4) atImInfty (𝓝 0) := by
    simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0)] using nome_tendsto_zero.pow 4
  have h := ((wEuler_jet.left (by decide)).comp nome_tendsto_zero).sub hq
  rw [sub_zero] at h
  refine h.congr fun τ ↦ ?_
  have hne : nome τ ≠ 0 := Complex.exp_ne_zero _
  rw [yCoord_eq_eulerProduct, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hne), one_mul]
  rfl

private theorem normalizedResidual_isBigO :
    (fun q : ℂ ↦ normalizedResidual q (eulerProduct xExponents q)
      (eulerProduct wExponents q - q ^ 4)) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ 13) := by
  have hn : 0 < 13 := by decide
  have hq : Jet 13 (fun q ↦ q) (fun q ↦ q) 0 :=
    Jet.refl tendsto_id
  have hc := @Jet.const 13
  have u := xEuler_jet
  have v := wEuler_jet.sub (hq.pow hn 4)
  have t₁ := v.pow hn 3
  have t₂ := (hq.mul hn u).mul hn (v.pow hn 2)
  have t₃ := (((hc 2).mul hn (hq.pow hn 2)).mul hn (u.pow hn 2)).mul hn v
  have t₄ := (((hc 2).mul hn (hq.pow hn 5)).mul hn u).mul hn v
  have t₅ := u.pow hn 4
  have t₆ := ((hc 3).mul hn (hq.pow hn 3)).mul hn (u.pow hn 3)
  have t₇ := ((hc 2).mul hn (hq.pow hn 6)).mul hn (u.pow hn 2)
  have hdiff := ((((((t₁.add t₂).add t₃).sub t₄).sub t₅).add t₆).sub t₇).diff
  have hcert := eval_isBigO_of_dvd residual_certificate
  simp only [evalAt_residual, evalAt_xJet, map_sub, evalAt_wJet, map_pow, evalAt_X] at hcert
  refine (hdiff.add hcert).congr_left fun q ↦ ?_
  unfold normalizedResidual
  ring

/-- At the cusp at infinity the actual cubic residual tends to zero at least as fast as the nome. -/
theorem residual_isBigO :
    (fun τ : ℍ ↦ cubicResidual (xCoord τ) (yCoord τ)) =O[atImInfty] nome := by
  obtain ⟨C, hC⟩ := (normalizedResidual_isBigO.comp_tendsto nome_tendsto_zero).bound
  apply IsBigO.of_bound C
  filter_upwards [hC] with τ hτ
  have hq : nome τ ≠ 0 := Complex.exp_ne_zero _
  have hx := xCoord_eq_eulerProduct τ
  have hy : yCoord τ = (eulerProduct wExponents (nome τ) - nome τ ^ 4) / nome τ ^ 4 := by
    rw [yCoord_eq_eulerProduct, sub_div, div_self (pow_ne_zero _ hq)]
  simp only [Function.comp_apply] at hτ
  rw [normalizedResidual_eq hq, ← hx, ← hy, norm_mul, norm_pow, norm_pow, pow_succ ‖nome τ‖ 12] at hτ
  exact (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hq) 12)).mp (by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hτ)

end

end Paper60.X18ModelWork.FourierAnalysis
