import SectionEightMixedConstants
import SectionEightEisenPeriods

/-! # Vanishing at all cusps for the mixed products at composite levels

At a cusp whose lower-left residue divides the second index, the two
second factors coincide. The first factors have opposite constant terms
by translation of the beta sum. This removes the need to evaluate the
second factor there.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen.Paired
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm UnitRow
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

variable {N s p : ℕ} [NeZero N] {u : ZMod N} {partner : Fin s → Fin s}

/-- A half-turn on a block of products. For a nonunit second index j
the twist fixes j and acts by negation modulo any divisor of j. -/
structure Level (N p : ℕ) [NeZero N] (u : ZMod N) : Prop where
  per : Periods N
  square : u * u = 1
  odd : ∀ x : ZMod N, beta (-x) = -beta x
  fix : ∀ j : ZMod N, j.val.gcd N = p → j * u = j ∧ ∃ x : ZMod N, j * x = u + 1
  fiber : ∀ j : ZMod N, (j * j⁻¹ = 1 ∨ j.val.gcd N = p) → ∀ k,
    Mixed.fiberCoeff p j k = ∑ r : ZMod N, if r*j = k then offset r - N else 0

private theorem flip (data : Level N p u) (i a c : ZMod N) (hc : c ∣ u + 1) :
    betaSum (i * u) a c = -betaSum i a c := by
  obtain ⟨z,hz⟩ := hc
  unfold betaSum
  rw [← Equiv.sum_comp (Equiv.subLeft (-(i*a)*z)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change beta (i * u * a + (-(i*a)*z - y)*c) = -beta (i*a + y*c)
  rw [show i * u * a + (-(i*a)*z - y)*c = -(i*a + y*c) by
        linear_combination i*a*hz]
  exact data.odd _

structure Boundary (p : ℕ) (u : ZMod N) (partner : Fin s → Fin s) (e : Fin s → Pair N) (w : Fin s → ℤ) : Prop where
  rows : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 ≠ 0 ∧
    ((e t).2 * (e t).2⁻¹ = 1 ∨ (e t).2.val.gcd N = p)
  inv : ∀ t, partner (partner t) = t
  pairs : ∀ t, e (partner t) = dilate e u t
  weights : ∀ t, w (partner t) = w t
  atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0
  atZero : ∀ k : ZMod N,
    ∑ t, w t * conv (poly (e t).1) (Mixed.fiberCoeff p (e t).2) k = 0

variable {e : Fin s → Pair N} {w : Fin s → ℤ}

private theorem cancellation (data : Level N p u) (h : Boundary p u partner e w) (γ : SL(2, ℤ))
    (hc : ¬ IsUnit (γ 1 0 : ZMod N)) :
    ∑ t, (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
    ∑ t, (w t : ℂ) * (((N : ℂ)⁻¹ * betaSum (e t).1 (γ 0 0) (γ 1 0)) *
      ((N : ℂ)⁻¹ * betaSum (e t).2 (γ 0 0) (γ 1 0))) := by
  let c := (γ 1 0 : ZMod N)
  let a := (γ 0 0 : ZMod N)
  let b (i : ZMod N) := (N : ℂ)⁻¹ * (betaSum i a c : ℂ)
  let f (i : ZMod N) := constantTermAt γ (series i)
  have first (t : Fin s) : constantTermAt γ (series (e t).1) = b (e t).1 :=
    constant_nonunit _ (IsUnit.of_mul_eq_one _ (h.rows t).1) _ hc
  simp_rw [first]
  let err (t : Fin s) := (w t : ℂ) * (b (e t).1 * (f (e t).2 - b (e t).2))
  have neg (t : Fin s) : err (partner t) = -err t := by
    by_cases hd : c ∣ (e t).2
    · have r := (h.rows t).2.2.resolve_left (fun hu =>
        hc (isUnit_of_dvd_unit hd (IsUnit.of_mul_eq_one _ hu)))
      obtain ⟨hj, x, hx⟩ := data.fix _ r
      have hh : c ∣ u + 1 := hd.trans ⟨x, hx.symm⟩
      have hn : b ((e t).1 * u) = -b (e t).1 := by
        simp only [b, flip data _ _ _ hh, Int.cast_neg, mul_neg]
      simp only [err, h.weights, h.pairs, dilate, hj, hn, neg_mul, mul_neg]
    · have hq : ¬ c ∣ (e (partner t)).2 := by
        rw [h.pairs]
        change ¬ c ∣ (e t).2 * u
        intro he
        apply hd
        have hmul := dvd_mul_of_dvd_left he (u : ZMod N)
        rwa [mul_assoc, data.square, mul_one] at hmul
      have eq (j : ZMod N) (hj : ¬ c ∣ j) : f j = b j := MixedCusp.constant_of_not_dvd j γ hj
      simp only [err, eq _ hd, eq _ hq, sub_self, mul_zero, neg_zero]
  let σ : Equiv.Perm (Fin s) := ⟨_, _, h.inv, h.inv⟩
  have he := Equiv.sum_comp σ err
  change (∑ t, err (partner t)) = ∑ t, err t at he
  simp_rw [neg, Finset.sum_neg_distrib] at he
  have hz : ∑ t, err t = 0 := by linear_combination -he / 2
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [err, mul_sub] using hz

/-- The nonunit cusps only require cancellation in the weighted sum. -/
theorem cusp_of_cancel [Nontrivial (ZMod N)] (data : Level N p u)
    (rows : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 ≠ 0 ∧
    ((e t).2 * (e t).2⁻¹ = 1 ∨ (e t).2.val.gcd N = p))
    (atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0)
    (atZero : ∀ k : ZMod N,
    ∑ t, w t * conv (poly (e t).1) (Mixed.fiberCoeff p (e t).2) k = 0)
    (cancel : ∀ γ : SL(2, ℤ), ¬ IsUnit (γ 1 0 : ZMod N) →
    ∑ t, (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
    ∑ t, (w t : ℂ) * (((N : ℂ)⁻¹ * betaSum (e t).1 (γ 0 0) (γ 1 0)) *
      ((N : ℂ)⁻¹ * betaSum (e t).2 (γ 0 0) (γ 1 0)))) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  have per := data.per
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  intro γ
  have hm (i j : ZMod N) : constantTermAt (k := 2) γ ((series i).mul (series j)) =
      constantTermAt γ (series i) * constantTermAt γ (series j) :=
    constantTermAt_mul γ _ _
  simp only [quad, map_sum, map_smul, smul_eq_mul, hm]
  have hu (t : Fin s) : IsUnit (e t).1 := IsUnit.of_mul_eq_one _ (rows t).1
  by_cases hc : ¬ IsUnit (γ 1 0 : ZMod N)
  · rw [cancel γ hc]
    obtain ⟨d,k,hk⟩ := per _ hc
    let a := (γ 0 0 : ZMod N)
    let r := (N : ℂ)⁻¹ * d
    have hcst (x : ZMod N) :
        (N : ℂ)⁻¹ * (betaSum x a (γ 1 0) : ℂ) = r * beta (x * (a*k)) := by
      rw [betaSum, hk, Int.cast_mul, ← mul_assoc, mul_assoc x]
    have he (t : Fin s) :
        (w t : ℂ) * ((N : ℂ)⁻¹ * (betaSum (e t).1 a (γ 1 0) : ℂ) *
          ((N : ℂ)⁻¹ * (betaSum (e t).2 a (γ 1 0) : ℂ))) =
        r ^ 2 * ((w t * (beta ((e t).1 * (a*k)) * beta ((e t).2 * (a*k))) : ℤ) : ℂ) := by
      rw [hcst, hcst]
      simp only [Int.cast_mul]
      ring
    refine (Finset.sum_congr rfl (fun t _ => he t)).trans ?_
    rw [← Finset.mul_sum, ← Int.cast_sum, atInfinity, Int.cast_zero, mul_zero]
  · replace hc := not_not.mp hc
    let x := -(γ 1 0 : ZMod N)⁻¹
    let a := -(N : ℂ)⁻¹
    let f (t : Fin s) := conv (poly (e t).1) (Mixed.fiberCoeff p (e t).2)
    have he (t : Fin s) :
        (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
        a ^ 2 * ∑ k, ((w t * f t k : ℤ) : ℂ) * ZMod.stdAddChar (k * x) := by
      rw [constant_unit _ (hu t) _ hc,
        MixedCusp.constant_of_fiber _ (rows t).2.1 _ (data.fiber _ (rows t).2.2) _ hc]
      change _ * (a * eval x _ * (a * eval x _)) = _
      rw [mul_mul_mul_comm a _ a, ← eval_conv, eval]
      simp only [f, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hz (k : ZMod N) : ∑ t, ((w t * f t k : ℤ) : ℂ) = 0 := by
      rw [← Int.cast_sum, show ∑ t, w t * f t k = 0 from atZero k, Int.cast_zero]
    simp only [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero, mul_zero]

theorem quad_cusp [Nontrivial (ZMod N)] (data : Level N p u) (h : Boundary p u partner e w) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  exact cusp_of_cancel data h.rows h.atInfinity h.atZero (cancellation data h)

#print axioms cusp_of_cancel
#print axioms quad_cusp

end
end Paper60.OggPort.Scan.Eisen.Paired
