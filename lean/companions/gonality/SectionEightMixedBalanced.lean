import SectionEightMixedCusp

/-! # Cancellation by grouping equal second indices

This replaces the half-turn when the orbit modulo sign has odd order.
For a nonunit second index j, the corresponding first indices are all
1 modulo j. Thus their beta sums coincide whenever c divides j. The
weights in that group sum to zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Paper60.OggPort.Scan.Eisen.Paired
open ModularForm UnitRow
open scoped MatrixGroups

variable {N s p : ℕ} [NeZero N] [Nontrivial (ZMod N)] {u : ZMod N}
variable {e : Fin s → Pair N} {w : Fin s → ℤ}

omit [Nontrivial (ZMod N)] in
private theorem beta_shift (a c z : ZMod N) : betaSum (1 + c*z) a c = betaSum 1 a c := by
  unfold betaSum
  conv => rhs; rw [← Equiv.sum_comp (Equiv.addLeft (z*a))]
  apply Finset.sum_congr rfl
  intro y _
  change beta ((1 + c*z)*a + y*c) = beta (1*a + (z*a+y)*c)
  congr 1
  ring

theorem balanced_cusp (data : Level N p u)
    (rows : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 ≠ 0 ∧
      ((e t).2 * (e t).2⁻¹ = 1 ∨ (e t).2.val.gcd N = p))
    (aligned : ∀ t, (e t).2.val.gcd N = p → ∃ x, (e t).1 = 1 + (e t).2 * x)
    (balanced : ∀ j : ZMod N, j.val.gcd N = p →
      ∑ t, (if (e t).2 = j then w t else 0) = 0)
    (atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0)
    (atZero : ∀ k : ZMod N,
      ∑ t, w t * conv (poly (e t).1) (Mixed.fiberCoeff p (e t).2) k = 0) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  refine cusp_of_cancel data rows atInfinity atZero ?_
  intro γ hc
  let c := (γ 1 0 : ZMod N)
  let a := (γ 0 0 : ZMod N)
  let b (i : ZMod N) := (N : ℂ)⁻¹ * (betaSum i a c : ℂ)
  let f (i : ZMod N) := constantTermAt γ (series i)
  let err (j : ZMod N) := if j.val.gcd N = p then b 1 * (f j - b j) else 0
  have term (t : Fin s) : f (e t).1 * f (e t).2 - b (e t).1 * b (e t).2 = err (e t).2 := by
    have first : f (e t).1 = b (e t).1 :=
      constant_nonunit _ (IsUnit.of_mul_eq_one _ (rows t).1) _ hc
    rw [first, ← mul_sub]
    by_cases hd : c ∣ (e t).2
    · have h := (rows t).2.2.resolve_left (fun hu =>
        hc (isUnit_of_dvd_unit hd (IsUnit.of_mul_eq_one _ hu)))
      obtain ⟨x, hx⟩ := aligned t h
      obtain ⟨y, hy⟩ := hd
      have hb : b (e t).1 = b 1 := by
        simp only [b, hx, hy, mul_assoc, beta_shift]
      simp only [err, h, ite_true, hb]
    · have he : f (e t).2 = b (e t).2 := MixedCusp.constant_of_not_dvd _ γ hd
      simp [err, he]
  have zero (j : ZMod N) :
      ∑ t, (if (e t).2 = j then (w t : ℂ) else 0) * err j = 0 := by
    by_cases hj : j.val.gcd N = p
    · have hz := congrArg (Int.cast : ℤ → ℂ) (balanced j hj)
      rw [← Finset.sum_mul]
      simp only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero] at hz
      rw [hz, zero_mul]
    · simp [err, hj]
  have hz : ∑ t, (w t : ℂ) * err (e t).2 = 0 := by
    have hh := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => zero j)
    rw [Finset.sum_comm] at hh
    simpa only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hz
  rw [← mul_sub]
  exact congrArg (fun z => (w t : ℂ) * z) (term t)

#print axioms balanced_cusp
end Paper60.OggPort.Scan.Eisen.Paired
