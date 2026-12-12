import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

/-! Analytic control of finite Euler products at a width-one cusp. -/

open Asymptotics Complex Filter
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section

namespace Paper60.IndependentWork.EulerProductAtCusp

/-- The two leading Euler factors of the Siegel function indexed by `j/N`. -/
def leadingFactors {R : Type*} [Ring R] (N j : ℕ) (q : R) : R :=
  (1 - q ^ j) * (1 - q ^ (N - j))

/-- The terms of an Euler product following its leading factor. -/
def eulerTail (N j : ℕ) (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * q ^ j)

/-- The Euler product part of the Siegel function indexed by `j/N`. -/
def eulerFactors (N j : ℕ) (q : ℂ) : ℂ :=
  leadingFactors N j q * (eulerTail N j q * eulerTail N (N - j) q)

private theorem q_pow_tendsto_zero {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun q : ℂ ↦ q ^ n) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun q : ℂ ↦ q ^ n) 0 := by fun_prop
  simpa only [zero_pow hn] using h.tendsto

/-- Two germs at `q = 0` have a common limit and differ by a term of order at least `n`. -/
structure Jet (n : ℕ) (f g : ℂ → ℂ) (a : ℂ) : Prop where
  right : Tendsto g (𝓝 0) (𝓝 a)
  diff : (fun q ↦ f q - g q) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ n)

namespace Jet

variable {n : ℕ} {f g h k : ℂ → ℂ} {a b : ℂ}

theorem left (hn : 0 < n) (u : Jet n f g a) : Tendsto f (𝓝 0) (𝓝 a) := by
  simpa using ((u.diff.trans_tendsto (q_pow_tendsto_zero hn.ne')).add u.right)

theorem refl (h : Tendsto f (𝓝 0) (𝓝 a)) : Jet n f f a :=
  ⟨h, by simpa only [sub_self] using isBigO_zero (fun q : ℂ ↦ q ^ n) (𝓝 (0 : ℂ))⟩

theorem trans (u : Jet n f g a) (v : Jet n g h a) : Jet n f h a :=
  ⟨v.right, (u.diff.add v.diff).congr_left (fun q ↦ by ring)⟩

theorem add (u : Jet n f g a) (v : Jet n h k b) :
    Jet n (fun q ↦ f q + h q) (fun q ↦ g q + k q) (a + b) :=
  ⟨u.right.add v.right, (u.diff.add v.diff).congr_left (fun q ↦ by ring)⟩

theorem sub (u : Jet n f g a) (v : Jet n h k b) :
    Jet n (fun q ↦ f q - h q) (fun q ↦ g q - k q) (a - b) :=
  ⟨u.right.sub v.right, (u.diff.sub v.diff).congr_left (fun q ↦ by ring)⟩

theorem mul (hn : 0 < n) (u : Jet n f g a) (v : Jet n h k b) :
    Jet n (fun q ↦ f q * h q) (fun q ↦ g q * k q) (a * b) := by
  refine ⟨u.right.mul v.right, ?_⟩
  have first := u.diff.mul (v.right.isBigO_one ℂ)
  have second := v.diff.mul ((u.left hn).isBigO_one ℂ)
  exact ((first.add second).congr_right (fun q ↦ mul_one _)).congr_left (fun q ↦ by ring)

theorem const (a : ℂ) : Jet n (fun _ ↦ a) (fun _ ↦ a) a :=
  refl tendsto_const_nhds

theorem pow (hn : 0 < n) (u : Jet n f g a) (k : ℕ) :
    Jet n (fun q ↦ f q ^ k) (fun q ↦ g q ^ k) (a ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hn u

theorem inv (hn : 0 < n) (u : Jet n f g a) (ha : a ≠ 0) :
    Jet n (fun q ↦ (f q)⁻¹) (fun q ↦ (g q)⁻¹) a⁻¹ := by
  refine ⟨u.right.inv₀ ha, ?_⟩
  have first : (fun q ↦ -(f q - g q) * (f q)⁻¹ * (g q)⁻¹) =O[𝓝 (0 : ℂ)]
      (fun q ↦ q ^ n) := ((u.diff.neg_left.mul (((u.left hn).inv₀ ha).isBigO_one ℂ)).mul
      ((u.right.inv₀ ha).isBigO_one ℂ)).congr_right (fun q ↦ by simp)
  refine first.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [(u.left hn).eventually_ne ha, u.right.eventually_ne ha] with q hf hg
  field_simp [hf, hg]
  ring

theorem zpow (hn : 0 < n) (u : Jet n f g a) (ha : a ≠ 0) (k : ℤ) :
    Jet n (fun q ↦ f q ^ k) (fun q ↦ g q ^ k) (a ^ k) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [zpow_natCast] using u.pow hn k
  · simpa only [zpow_neg, zpow_natCast] using (u.pow hn k).inv hn (pow_ne_zero k ha)

theorem prod (hn : 0 < n) {ι : Type*} (s : Finset ι) {f g : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, Jet n (f i) (g i) (a i)) :
    Jet n (fun q ↦ ∏ i ∈ s, f i q) (fun q ↦ ∏ i ∈ s, g i q) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul hn (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Jet

private theorem eulerTail_jet {n N : ℕ} (hN : 0 < N) (j : ℕ)
    (hj : n ≤ N + j) : Jet n (eulerTail N j) (fun _ ↦ 1) 1 := by
  refine ⟨tendsto_const_nhds, IsBigO.of_bound 2 ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with q hq
  have hsmall : ‖q‖ < 1 / 4 := mem_ball_zero_iff.mp hq
  have hq₁ : ‖q‖ ≤ 1 := by linarith
  let A := ‖q ^ N‖
  let B := ‖q ^ j‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have ha : A < 1 / 4 := by
    change ‖q ^ N‖ < _
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg q) hq₁ hN).trans_lt
      (by simpa only [pow_one] using hsmall)
  have hb : B ≤ 1 := by
    change ‖q ^ j‖ ≤ _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq₁
  let Y := A * B / (1 - A)
  have ha₁ : 0 < 1 - A := by linarith
  have hY₀ : 0 ≤ Y := div_nonneg (mul_nonneg hA hB) ha₁.le
  have hY : Y < 1 / 3 := by
    apply (div_lt_iff₀ ha₁).mpr
    linarith [mul_le_of_le_one_right hA hb]
  have hY₁ : 0 < 1 - Y := by linarith
  have htail := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le (q := q ^ N)
    (by change A < 1; linarith) (q ^ j)
  change ‖eulerTail N j q - 1‖ ≤ 2 * ‖q ^ n‖
  calc
    ‖eulerTail N j q - 1‖ ≤ Real.exp Y - 1 := htail
    _ ≤ Y / (1 - Y) := by
      have hh := Real.exp_bound_div_one_sub_of_interval hY₀ (by linarith : Y < 1)
      calc
        _ ≤ 1 / (1 - Y) - 1 := sub_le_sub_right hh 1
        _ = _ := by
          field_simp [hY₁.ne']
          ring
    _ = (A * B) / ((1 - A) * (1 - Y)) := by rw [div_div]
    _ ≤ 2 * (A * B) := by
      apply (div_le_iff₀ (mul_pos ha₁ hY₁)).mpr
      have hh : (1 / 2 : ℝ) ≤ (1 - A) * (1 - Y) := calc
        _ = (3 / 4) * (2 / 3) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) ha₁.le
      nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hA hB)]
    _ ≤ 2 * ‖q ^ n‖ := by
      have hh : A * B ≤ ‖q ^ n‖ := by
        dsimp only [A, B]
        rw [← norm_mul, ← pow_add, norm_pow, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq₁ hj
      linarith

/-- For nonzero indices below the level, the first discarded factor has exponent at least
`N + 1`. -/
theorem eulerFactors_jet_succ {n N : ℕ} (hn : 0 < n) (hN : n ≤ N + 1)
    (j : ℕ) (hj : 0 < j) (hj' : j < N) :
    Jet n (eulerFactors N j) (leadingFactors N j) 1 := by
  have h : Tendsto (leadingFactors N j : ℂ → ℂ) (𝓝 0) (𝓝 1) := by
    change Tendsto (fun q : ℂ ↦ (1 - q ^ j) * (1 - q ^ (N - j))) (𝓝 0) (𝓝 1)
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (q_pow_tendsto_zero hj.ne')).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub (q_pow_tendsto_zero (by omega : N - j ≠ 0)))
  unfold eulerFactors
  simpa only [mul_one] using (Jet.refl h).mul hn
    ((eulerTail_jet (by omega) j (by omega)).mul hn
      (eulerTail_jet (by omega) (N - j) (by omega)))

/-- Omitting the Euler tails preserves the first `n` Taylor coefficients. -/
theorem eulerFactors_jet {n N : ℕ} (hn : 0 < n) (hN : n ≤ N)
    (j : ℕ) (hj : 0 < j) (hj' : j < N) :
    Jet n (eulerFactors N j) (leadingFactors N j) 1 :=
  eulerFactors_jet_succ hn (by omega) j hj hj'

/-- The parameter `q = exp(2πiτ)` at the cusp infinity. -/
def nome (τ : ℍ) : ℂ := Complex.exp (2 * π * I * (τ : ℂ))

theorem nome_tendsto_zero : Tendsto nome atImInfty (𝓝 0) := by
  unfold nome
  simpa only [ofReal_one, one_mul, ofReal_zero, add_zero] using
    TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add (x := 1) zero_lt_one 0

private theorem tprod_shift {N : ℕ} (hN : 0 < N) (q : ℂ) (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (j : ℕ) (hj : j ≤ N) :
    (∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ j)⁻¹)) =
      (1 - q ^ (N - j)) * eulerTail N (N - j) q := by
  have hc : q ^ N * (q ^ j)⁻¹ = q ^ (N - j) := by
    calc
      q ^ N * (q ^ j)⁻¹ = (q ^ (N - j) * q ^ j) * (q ^ j)⁻¹ := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      _ = q ^ (N - j) := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hq₀), mul_one]
  have hsmall : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hN.ne'
  have h := TauCeti.tprod_one_sub_pow_mul_eq hsmall ((q ^ j)⁻¹)
  rw [hc] at h
  exact h

/-- In the variable `q = exp(2πiτ)`, the Siegel function at `Nτ` splits into its phase and
its two leading Euler factors followed by the two shifted tails. -/
theorem siegelFunction_eq_eulerFactors {N : ℕ} (hN : 0 < N) (τ : ℍ) (j : ℕ) (hj : j ≤ N) :
    TauCeti.ModularForm.siegelFunction ![(j : ℝ) / N, 0] (N * (τ : ℂ)) =
      -Complex.exp (π * I * (bernoulliFun 2 ((j : ℝ) / N) : ℂ) * (N * (τ : ℂ))) *
        eulerFactors N j (nome τ) := by
  have hτ : 0 < (N * (τ : ℂ)).im := by
    have h : (0 : ℝ) < N * (τ : ℂ).im := mul_pos (by exact_mod_cast hN) τ.im_pos
    simpa [Complex.mul_im] using h
  have hq₀ : nome τ ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖nome τ‖ < 1 := by
    exact UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hqN : Complex.exp (2 * π * I * (N * (τ : ℂ))) = nome τ ^ N := by
    unfold nome
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hqj : Complex.exp (2 * π * I * ((((j : ℝ) / N : ℝ) : ℂ) * (N * (τ : ℂ)))) =
      nome τ ^ j := by
    unfold nome
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hN₀]
  rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ hτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, add_zero, mul_one, hqN, hqj, Complex.exp_neg]
  rw [tprod_shift hN _ hq hq₀ _ hj]
  unfold eulerFactors leadingFactors eulerTail
  ring

end Paper60.IndependentWork.EulerProductAtCusp
