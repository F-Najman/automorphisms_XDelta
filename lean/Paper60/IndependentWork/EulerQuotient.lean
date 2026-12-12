import Paper60.IndependentWork.GeneralizedEta
import Paper60.IndependentWork.EulerProductAtCusp
import Mathlib.Analysis.Polynomial.Basic

/-! Finite Fourier certificates for pole-normalized quotients of generalized eta functions. -/

namespace Paper60.IndependentWork.EulerQuotient

open Asymptotics Complex Filter Polynomial
open UpperHalfPlane hiding I
open EulerProductAtCusp GeneralizedEta
open X13Hyperelliptic (etaProd siegelProd row scale coe_scale)
open scoped Real Topology

noncomputable section

def prefactorProduct {R : Type*} [CommRing R] (N : ℕ) (e : Fin (N / 2) → ℤ) (q : R) : R :=
  ∏ i : Fin (N / 2), leadingFactors N (i.val + 1) q ^ (e i).toNat

/-- The Euler product remaining after the powers of the nome cancel. -/
def eulerProduct (N : ℕ) (e : Fin (N / 2) → ℤ) (q : ℂ) : ℂ :=
  ∏ i : Fin (N / 2), eulerFactors N (i.val + 1) q ^ e i

def evalAt (q : ℂ) : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) q

theorem evalAt_continuous (p : Polynomial ℤ) : Continuous fun q : ℂ ↦ evalAt q p := by
  change Continuous fun q : ℂ ↦ Polynomial.eval₂ (Int.castRingHom ℂ) q p
  simpa only [Polynomial.eval_map] using (p.map (Int.castRingHom ℂ)).continuous

@[simp] theorem evalAt_X (q : ℂ) : evalAt q X = q := by
  simp [evalAt]

@[simp] private theorem evalAt_prefactorProduct (N : ℕ) (q : ℂ) (e : Fin (N / 2) → ℤ) :
    evalAt q (prefactorProduct N e X) = prefactorProduct N e q := by
  simp [prefactorProduct, leadingFactors]

theorem eval_isBigO_of_dvd {n : ℕ} {p : Polynomial ℤ} (h : X ^ n ∣ p) :
    (fun q : ℂ ↦ evalAt q p) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ n) := by
  obtain ⟨r, hr⟩ := h
  refine ((isBigO_refl (fun q : ℂ ↦ q ^ n) (𝓝 0)).mul
    ((evalAt_continuous r).continuousAt.tendsto.isBigO_one ℂ)).congr
      (fun q ↦ ?_) (fun q ↦ mul_one _)
  simp [hr]

private theorem prefactorProduct_tendsto (N : ℕ) (e : Fin (N / 2) → ℤ) :
    Tendsto (fun q : ℂ ↦ prefactorProduct N e q) (𝓝 0) (𝓝 1) := by
  have hi (i : Fin (N / 2)) : 0 < i.val + 1 ∧ i.val + 1 < N := by
    have := i.isLt
    omega
  have ht (i : Fin (N / 2)) : Tendsto (fun q : ℂ ↦ leadingFactors N (i.val + 1) q) (𝓝 0) (𝓝 1) :=
    (eulerFactors_jet_succ (n := 1) (by decide) (by omega) _ (hi i).1 (hi i).2).right
  have h := Jet.prod (n := 1) (by decide) Finset.univ
    (f := fun i q ↦ leadingFactors N (i.val + 1) q ^ (e i).toNat)
    (a := fun _ ↦ 1) (fun i _ ↦ by
      simpa only [one_pow] using (Jet.refl (ht i)).pow (by decide) (e i).toNat)
  rw [Finset.prod_const_one] at h
  exact h.right

private theorem eulerProduct_jet (N n : ℕ) (hn : 0 < n) (hN : n ≤ N + 1)
    (e : Fin (N / 2) → ℤ) :
    Jet n (eulerProduct N e) (fun q ↦ prefactorProduct N e q / prefactorProduct N (fun i ↦ -e i) q) 1 := by
  have h := Jet.prod hn Finset.univ (f := fun (i : Fin (N / 2)) q ↦ eulerFactors N (i.val + 1) q ^ e i)
    (a := fun _ ↦ 1) (fun i _ ↦ by
      simpa only [one_zpow] using (eulerFactors_jet_succ hn hN (i.val + 1)
        (by omega) (by have := i.isLt; omega)).zpow hn one_ne_zero (e i))
  have ht : Tendsto (fun q : ℂ ↦ prefactorProduct N e q / prefactorProduct N (fun i ↦ -e i) q)
      (𝓝 0) (𝓝 (1 / 1)) :=
    (prefactorProduct_tendsto N e).div (prefactorProduct_tendsto N (fun i ↦ -e i)) one_ne_zero
  refine ⟨by simpa only [div_one] using ht, ?_⟩
  refine h.diff.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  have hq₁ : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  have hf (i : Fin (N / 2)) : leadingFactors N (i.val + 1) q ≠ 0 := by
    exact mul_ne_zero (TauCeti.one_sub_pow_ne_zero hq₁ (by omega))
      (TauCeti.one_sub_pow_ne_zero hq₁ (by have := i.isLt; omega))
  change (eulerProduct N e q - ∏ i : Fin (N / 2), leadingFactors N (i.val + 1) q ^ e i) =
    eulerProduct N e q - prefactorProduct N e q / prefactorProduct N (fun i ↦ -e i) q
  apply congrArg (fun w : ℂ ↦ eulerProduct N e q - w)
  unfold prefactorProduct
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  conv_lhs => rw [← (e i).toNat_sub_toNat_neg, zpow_sub₀ (hf i), zpow_natCast, zpow_natCast]

theorem eulerProduct_jet_of_cert (N n : ℕ) (hn : 0 < n) (hN : n ≤ N + 1)
    (e : Fin (N / 2) → ℤ) (p : Polynomial ℤ)
    (hp : Tendsto (fun q : ℂ ↦ evalAt q p) (𝓝 0) (𝓝 1))
    (h : X ^ n ∣ prefactorProduct N e X - p * prefactorProduct N (fun i ↦ -e i) X) :
    Jet n (eulerProduct N e) (fun q ↦ evalAt q p) 1 := by
  refine (eulerProduct_jet N n hn hN e).trans ⟨hp, ?_⟩
  have h₂ := (eval_isBigO_of_dvd h).mul
    (((prefactorProduct_tendsto N (fun i ↦ -e i)).inv₀ one_ne_zero).isBigO_one ℂ)
  refine (h₂.congr_right (fun q ↦ mul_one _)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [(prefactorProduct_tendsto N (fun i ↦ -e i)).eventually_ne one_ne_zero] with q hq
  simp only [map_sub, map_mul, evalAt_prefactorProduct]
  field_simp [hq]

theorem etaProd_eq_eulerProduct (N : ℕ) [NeZero N] (e : Fin (N / 2) → ℤ) (τ : ℍ) (k : ℤ)
    (hs : ∑ i : Fin (N / 2), e i = 0)
    (hb : N * (∑ i : Fin (N / 2), (e i : ℝ) *
      bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / N)) = 2 * k) :
    etaProd N Finset.univ etaIndex e τ = nome τ ^ k * eulerProduct N e (nome τ) := by
  have hterm (i : Fin (N / 2)) :
      TauCeti.ModularForm.siegelFunction (fun j ↦ (row etaIndex i j : ℝ) / N)
        (scale N τ : ℂ) =
      ((-1 : ℂ) * Complex.exp (π * I *
        (bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / N) : ℂ) * (N * (τ : ℂ)))) *
        eulerFactors N (i.val + 1) (nome τ) := by
    have hr : (fun j ↦ (row etaIndex i j : ℝ) / N) =
        ![(((i.val + 1 : ℕ) : ℝ) / N), 0] := by
      ext j
      fin_cases j <;> simp [row, etaIndex]
    rw [hr, coe_scale]
    simpa only [neg_one_mul] using
      siegelFunction_eq_eulerFactors (N := N) (NeZero.pos N) τ (i.val + 1) (by have := i.isLt; omega)
  have hp : etaProd N Finset.univ etaIndex e τ =
      ∏ i : Fin (N / 2), (((-1 : ℂ) * Complex.exp (π * I *
        (bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / N) : ℂ) * (N * (τ : ℂ)))) *
        eulerFactors N (i.val + 1) (nome τ)) ^ e i := by
    unfold etaProd siegelProd
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ e i) (hterm i)
  rw [hp]
  simp_rw [mul_zpow, Finset.prod_mul_distrib]
  rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by simp : IsUnit (-1 : ℂ)), hs, zpow_zero, one_mul]
  simp only [← Complex.exp_intCast_mul, ← Complex.exp_sum]
  have he : (∑ i : Fin (N / 2), (e i : ℂ) *
      (π * I * (bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / N) : ℂ) * (N * (τ : ℂ)))) =
      π * I * (τ : ℂ) * (N *
        ((∑ i : Fin (N / 2), (e i : ℝ) * bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / N) : ℝ) : ℂ)) := by
    push_cast
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb' : (N : ℂ) * ↑(∑ i : Fin (N / 2), (e i : ℝ) *
      bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / N)) = 2 * (k : ℂ) := by exact_mod_cast hb
  rw [he, hb', eulerProduct, nome, ← Complex.exp_intCast_mul]
  congr 2
  ring

end

end Paper60.IndependentWork.EulerQuotient
