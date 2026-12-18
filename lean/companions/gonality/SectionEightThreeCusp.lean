import SectionEightMixedCusp
import SectionEightThreeFiber

/-! # Cusp criterion with several kinds of nonunit second index

Group products by their second index j. The extra term can only occur
when the lower-left residue c divides j. The first beta sum is evaluated
at a multiple of an annihilator of c and hence of j. A finite vanishing
condition for each j eliminates the extra term.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm UnitRow
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

structure FiberLevel (N p : ℕ) [NeZero N] : Prop where
  per : ∀ c : ZMod N, c * c⁻¹ ≠ 1 → ∃ (d : ℤ) (k : ZMod N), c*k = 0 ∧
    ∀ x : ZMod N, (∑ y, beta (x+y*c)) = d * beta (x*k)
  fiber : ∀ j : ZMod N, (j * j⁻¹ = 1 ∨ j.val.gcd N = 2 ∨ j.val.gcd N = p) → ∀ k,
    Three.fiber j k = ∑ r : ZMod N, if r*j = k then offset r - N else 0

variable {N s p : ℕ} [NeZero N] {e : Fin s → Pair N} {w : Fin s → ℤ}

/-- The extra second indices may come from several gcd classes. -/
theorem fiber_cusp_of_rows [Nontrivial (ZMod N)]
    (per : ∀ c : ZMod N, c * c⁻¹ ≠ 1 → ∃ (d : ℤ) (k : ZMod N), c*k = 0 ∧
      ∀ x : ZMod N, (∑ y, beta (x+y*c)) = d * beta (x*k))
    (rows : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 ≠ 0 ∧
      ∀ k, Three.fiber (e t).2 k =
        ∑ r : ZMod N, if r*(e t).2 = k then offset r - N else 0)
    (grouped : ∀ j x : ZMod N, j ≠ 0 → j*x = 0 →
      ∑ t, (if (e t).2 = j then w t * beta ((e t).1*x) else 0) = 0)
    (atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0)
    (atZero : ∀ k : ZMod N, ∑ t, w t * conv (poly (e t).1) (Three.fiber (e t).2) k = 0) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  intro γ
  have hm (i j : ZMod N) : constantTermAt (k := 2) γ ((series i).mul (series j)) =
      constantTermAt γ (series i) * constantTermAt γ (series j) :=
    constantTermAt_mul γ _ _
  simp only [quad, map_sum, map_smul, smul_eq_mul, hm]
  have hu (t : Fin s) : IsUnit (e t).1 := IsUnit.of_mul_eq_one _ (rows t).1
  by_cases hc : ¬ IsUnit (γ 1 0 : ZMod N)
  · let c := (γ 1 0 : ZMod N)
    let a := (γ 0 0 : ZMod N)
    obtain ⟨d,k,hck,hk⟩ := per c (fun h => hc (IsUnit.of_mul_eq_one _ h))
    let r := (N : ℂ)⁻¹ * d
    let b (i : ZMod N) := (N : ℂ)⁻¹ * (betaSum i a c : ℂ)
    let err (j : ZMod N) := constantTermAt γ (series j) - b j
    have hcst (x : ZMod N) : b x = r * beta (x * (a*k)) := by
      unfold b r
      rw [betaSum, hk, Int.cast_mul, ← mul_assoc, mul_assoc x]
    have zero (j : ZMod N) :
        ∑ t, (if (e t).2 = j then (w t : ℂ) * b (e t).1 else 0) * err j = 0 := by
      by_cases hj : j = 0
      · simp [hj, fun t => (rows t).2.1]
      by_cases hd : c ∣ j
      · have hz := congrArg (Int.cast : ℤ → ℂ) (grouped j (a*k) hj (by
          obtain ⟨y,rfl⟩ := hd
          change (c*y)*(a*k) = 0
          rw [show (c*y)*(a*k) = y*a*(c*k) by ring, hck, mul_zero]))
        simp only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero, Int.cast_mul] at hz
        rw [← Finset.sum_mul]
        suffices (∑ t, if (e t).2 = j then (w t : ℂ) * b (e t).1 else 0) = r * 0 by
          rw [this, mul_zero, zero_mul]
        refine Eq.trans ?_ (congrArg (fun z => r*z) hz)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [hcst]
        split <;> ring
      · have h : err j = 0 := sub_eq_zero.mpr (MixedCusp.constant_of_not_dvd _ γ hd)
        simp [h]
    have hz : ∑ t, (w t : ℂ) * b (e t).1 * err (e t).2 = 0 := by
      have hh := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => zero j)
      rw [Finset.sum_comm] at hh
      simpa only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh
    have he (t : Fin s) :
        (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
        (w t : ℂ) * b (e t).1 * err (e t).2 +
        r ^ 2 * ((w t * (beta ((e t).1 * (a*k)) * beta ((e t).2 * (a*k))) : ℤ) : ℂ) := by
      have h : constantTermAt γ (series (e t).1) = b (e t).1 := constant_nonunit _ (hu t) _ hc
      rw [h, hcst]
      unfold err
      rw [hcst]
      simp only [Int.cast_mul]
      ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, hz, ← Finset.mul_sum, ← Int.cast_sum, atInfinity, Int.cast_zero,
      mul_zero, zero_add]
  · replace hc := not_not.mp hc
    let x := -(γ 1 0 : ZMod N)⁻¹
    let a := -(N : ℂ)⁻¹
    let f (t : Fin s) := conv (poly (e t).1) (Three.fiber (e t).2)
    have he (t : Fin s) :
        (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
        a ^ 2 * ∑ k, ((w t * f t k : ℤ) : ℂ) * ZMod.stdAddChar (k * x) := by
      rw [constant_unit _ (hu t) _ hc,
        MixedCusp.constant_of_fiber _ (rows t).2.1 _ (rows t).2.2 _ hc]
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

theorem fiber_cusp [Nontrivial (ZMod N)] (data : FiberLevel N p)
    (rows : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 ≠ 0 ∧
      ((e t).2 * (e t).2⁻¹ = 1 ∨ (e t).2.val.gcd N = 2 ∨ (e t).2.val.gcd N = p))
    (grouped : ∀ j x : ZMod N, j ≠ 0 → j*x = 0 →
      ∑ t, (if (e t).2 = j then w t * beta ((e t).1*x) else 0) = 0)
    (atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0)
    (atZero : ∀ k : ZMod N, ∑ t, w t * conv (poly (e t).1) (Three.fiber (e t).2) k = 0) :
    quad e w ∈ cuspFormSubmodule _ _ :=
  fiber_cusp_of_rows data.per
    (fun t => ⟨(rows t).1, (rows t).2.1, data.fiber _ (rows t).2.2⟩)
    grouped atInfinity atZero

#print axioms fiber_cusp_of_rows
#print axioms fiber_cusp

end
end Paper60.OggPort.Scan.Eisen
