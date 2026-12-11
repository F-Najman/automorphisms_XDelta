import TauCeti.Analysis.SpecialFunctions.QPochhammer
import Mathlib.Algebra.Polynomial.Div

/-! Analytic control of the finite Euler products used at the width-one cusp of X₁(16). -/

open Asymptotics Filter
open scoped Topology

noncomputable section

namespace Paper60.OpenAILevel16Work.QuinticIdentity

/-- The two leading Euler factors of the Siegel function indexed by `j/16`. -/
def leadingFactors {R : Type*} [Ring R] (j : ℕ) (q : R) : R :=
  (1 - q ^ j) * (1 - q ^ (16 - j))

/-- The terms of an Euler product following its leading factor. -/
def eulerTail (j : ℕ) (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - (q ^ 16) ^ (n + 1) * q ^ j)

/-- The Euler product part of the Siegel function indexed by `j/16`. -/
def eulerFactors (j : ℕ) (q : ℂ) : ℂ :=
  leadingFactors j q * (eulerTail j q * eulerTail (16 - j) q)

private theorem q_pow_tendsto_zero {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun q : ℂ ↦ q ^ n) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun q : ℂ ↦ q ^ n) 0 := by fun_prop
  simpa only [zero_pow hn] using h.tendsto

/-- Two germs at `q = 0` have a common limit and agree through degree ten. -/
structure Jet (f g : ℂ → ℂ) (a : ℂ) : Prop where
  right : Tendsto g (𝓝 0) (𝓝 a)
  diff : (fun q ↦ f q - g q) =O[𝓝 (0 : ℂ)] (fun q ↦ q ^ 11)

namespace Jet

variable {f g h k : ℂ → ℂ} {a b : ℂ}

theorem left (u : Jet f g a) : Tendsto f (𝓝 0) (𝓝 a) := by
  simpa using ((u.diff.trans_tendsto (q_pow_tendsto_zero (by decide))).add u.right)

theorem refl (h : Tendsto f (𝓝 0) (𝓝 a)) : Jet f f a :=
  ⟨h, by simpa only [sub_self] using isBigO_zero (fun q : ℂ ↦ q ^ 11) (𝓝 (0 : ℂ))⟩

theorem trans (u : Jet f g a) (v : Jet g h a) : Jet f h a :=
  ⟨v.right, (u.diff.add v.diff).congr_left (fun q ↦ by ring)⟩

theorem add (u : Jet f g a) (v : Jet h k b) :
    Jet (fun q ↦ f q + h q) (fun q ↦ g q + k q) (a + b) :=
  ⟨u.right.add v.right, (u.diff.add v.diff).congr_left (fun q ↦ by ring)⟩

theorem sub (u : Jet f g a) (v : Jet h k b) :
    Jet (fun q ↦ f q - h q) (fun q ↦ g q - k q) (a - b) :=
  ⟨u.right.sub v.right, (u.diff.sub v.diff).congr_left (fun q ↦ by ring)⟩

theorem mul (u : Jet f g a) (v : Jet h k b) :
    Jet (fun q ↦ f q * h q) (fun q ↦ g q * k q) (a * b) := by
  refine ⟨u.right.mul v.right, ?_⟩
  have first := u.diff.mul (v.right.isBigO_one ℂ)
  have second := v.diff.mul (u.left.isBigO_one ℂ)
  exact ((first.add second).congr_right (fun q ↦ mul_one _)).congr_left (fun q ↦ by ring)

theorem const (a : ℂ) : Jet (fun _ ↦ a) (fun _ ↦ a) a :=
  refl tendsto_const_nhds

theorem pow (u : Jet f g a) (n : ℕ) : Jet (fun q ↦ f q ^ n) (fun q ↦ g q ^ n) (a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul u

theorem inv (u : Jet f g a) (ha : a ≠ 0) :
    Jet (fun q ↦ (f q)⁻¹) (fun q ↦ (g q)⁻¹) a⁻¹ := by
  refine ⟨u.right.inv₀ ha, ?_⟩
  have first : (fun q ↦ -(f q - g q) * (f q)⁻¹ * (g q)⁻¹) =O[𝓝 (0 : ℂ)]
      (fun q ↦ q ^ 11) := ((u.diff.neg_left.mul ((u.left.inv₀ ha).isBigO_one ℂ)).mul
      ((u.right.inv₀ ha).isBigO_one ℂ)).congr_right (fun q ↦ by simp)
  refine first.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [u.left.eventually_ne ha, u.right.eventually_ne ha] with q hf hg
  field_simp [hf, hg]
  ring

theorem zpow (u : Jet f g a) (ha : a ≠ 0) (n : ℤ) :
    Jet (fun q ↦ f q ^ n) (fun q ↦ g q ^ n) (a ^ n) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa only [zpow_natCast] using u.pow k
  · simpa only [zpow_neg, zpow_natCast] using (u.pow k).inv (pow_ne_zero k ha)

theorem prod {ι : Type*} (s : Finset ι) {f g : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, Jet (f i) (g i) (a i)) :
    Jet (fun q ↦ ∏ i ∈ s, f i q) (fun q ↦ ∏ i ∈ s, g i q) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Jet

private theorem eulerTail_jet (j : ℕ) : Jet (eulerTail j) (fun _ ↦ 1) 1 := by
  refine ⟨tendsto_const_nhds, IsBigO.of_bound 2 ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with q hq
  have hsmall : ‖q‖ < 1 / 4 := mem_ball_zero_iff.mp hq
  have hq₁ : ‖q‖ ≤ 1 := by linarith
  have hq₁₆ : ‖q ^ 16‖ < 1 / 4 := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg q) hq₁ (by decide : 1 ≤ 16)).trans_lt (by simpa only [pow_one] using hsmall)
  have htail := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le_div (q := q ^ 16)
    (by linarith) (w := q ^ j) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq₁)
  change ‖eulerTail j q - 1‖ ≤ 2 * ‖q ^ 11‖
  apply htail.trans
  apply (div_le_iff₀ (show 0 < 1 - 2 * ‖q ^ 16‖ by linarith)).2
  calc
    ‖q ^ 16‖ ≤ ‖q ^ 11‖ := by
      simp only [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq₁ (by decide)
    _ ≤ 2 * ‖q ^ 11‖ * (1 - 2 * ‖q ^ 16‖) := by
      calc
        ‖q ^ 11‖ = ‖q ^ 11‖ * 1 := by ring
        _ ≤ ‖q ^ 11‖ * (2 * (1 - 2 * ‖q ^ 16‖)) := by gcongr; linarith
        _ = _ := by ring

/-- Omitting the Euler tails preserves the first eleven Taylor coefficients. -/
theorem eulerFactors_jet (j : ℕ) (hj : 0 < j) (hj' : j < 16) :
    Jet (eulerFactors j) (leadingFactors j) 1 := by
  have h : Tendsto (leadingFactors j : ℂ → ℂ) (𝓝 0) (𝓝 1) := by
    change Tendsto (fun q : ℂ ↦ (1 - q ^ j) * (1 - q ^ (16 - j))) (𝓝 0) (𝓝 1)
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (q_pow_tendsto_zero hj.ne')).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub (q_pow_tendsto_zero (by omega : 16 - j ≠ 0)))
  unfold eulerFactors
  simpa only [mul_one] using (Jet.refl h).mul
    ((eulerTail_jet j).mul (eulerTail_jet (16 - j)))

end Paper60.OpenAILevel16Work.QuinticIdentity
