import SectionEightEisen63Constants
import SectionEightEisenPeriods

/-! # Vanishing at all cusps for the mixed products at level 63

At a cusp whose lower-left residue divides the second index, the two
second factors coincide. The first factors have opposite constant terms
by translation of the beta sum. This removes the need to evaluate the
second factor there.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen.MixedCusp
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm UnitRow
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

private theorem flip (i a c : ZMod 63) (hc : c ∣ 56) :
    betaSum (i * 55) a c = -betaSum i a c := by
  obtain ⟨z,hz⟩ := hc
  unfold betaSum
  rw [← Equiv.sum_comp (Equiv.subLeft (-(i*a)*z)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change beta (i * 55 * a + (-(i*a)*z - y)*c) = -beta (i*a + y*c)
  rw [show i * 55 * a + (-(i*a)*z - y)*c = -(i*a + y*c) by
        linear_combination i*a*hz]
  exact Mixed63.odd _

structure Boundary (e : Fin 180 → Pair 63) (w : Fin 180 → ℤ) : Prop where
  rows : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 ≠ 0 ∧
    ((e t).2 * (e t).2⁻¹ = 1 ∨ ((e t).2 * 9 = 0 ∧ (e t).2 * 3 ≠ 0))
  pairs : ∀ t, e (Mixed63.partner t) = dilate e 55 t
  weights : ∀ t, w (Mixed63.partner t) = w t
  atInfinity : ∀ a : ZMod 63, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0
  atZero : ∀ k : ZMod 63,
    ∑ t, w t * conv (poly (e t).1) (Mixed63.coeff (e t).2) k = 0

variable {e : Fin 180 → Pair 63} {w : Fin 180 → ℤ}

private theorem cancellation (h : Boundary e w) (γ : SL(2, ℤ))
    (hc : ¬ IsUnit (γ 1 0 : ZMod 63)) :
    ∑ t, (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
    ∑ t, (w t : ℂ) * ((((63 : ℕ) : ℂ)⁻¹ * betaSum (e t).1 (γ 0 0) (γ 1 0)) *
      (((63 : ℕ) : ℂ)⁻¹ * betaSum (e t).2 (γ 0 0) (γ 1 0))) := by
  let c := (γ 1 0 : ZMod 63)
  let a := (γ 0 0 : ZMod 63)
  let b (i : ZMod 63) := ((63 : ℕ) : ℂ)⁻¹ * (betaSum i a c : ℂ)
  let f (i : ZMod 63) := constantTermAt γ (series i)
  have first (t : Fin 180) : constantTermAt γ (series (e t).1) = b (e t).1 :=
    constant_nonunit _ (IsUnit.of_mul_eq_one _ (h.rows t).1) _ hc
  simp_rw [first]
  let err (t : Fin 180) := (w t : ℂ) * (b (e t).1 * (f (e t).2 - b (e t).2))
  have neg (t : Fin 180) : err (Mixed63.partner t) = -err t := by
    by_cases hd : c ∣ (e t).2
    · have r := (h.rows t).2.2.resolve_left (fun hu =>
        hc (isUnit_of_dvd_unit hd (IsUnit.of_mul_eq_one _ hu)))
      obtain ⟨hj, x, hx⟩ := Mixed63.seven _ r.1 r.2
      have hh : c ∣ 56 := hd.trans ⟨x, hx.symm⟩
      have hn : b ((e t).1 * 55) = -b (e t).1 := by
        simp only [b, flip _ _ _ hh, Int.cast_neg, mul_neg]
      simp only [err, h.weights, h.pairs, dilate, hj, hn, neg_mul, mul_neg]
    · have hq : ¬ c ∣ (e (Mixed63.partner t)).2 := by
        rw [h.pairs]
        change ¬ c ∣ (e t).2 * 55
        intro he
        apply hd
        have hmul := dvd_mul_of_dvd_left he (55 : ZMod 63)
        rwa [mul_assoc, show (55 : ZMod 63) * 55 = 1 by decide, mul_one] at hmul
      have eq (j : ZMod 63) (hj : ¬ c ∣ j) : f j = b j := constant_of_not_dvd j γ hj
      simp only [err, eq _ hd, eq _ hq, sub_self, mul_zero, neg_zero]
  let σ : Equiv.Perm (Fin 180) := ⟨_, _, Mixed63.partner_inv, Mixed63.partner_inv⟩
  have he := Equiv.sum_comp σ err
  change (∑ t, err (Mixed63.partner t)) = ∑ t, err t at he
  simp_rw [neg, Finset.sum_neg_distrib] at he
  have hz : ∑ t, err t = 0 := by linear_combination -he / 2
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [err, mul_sub] using hz

theorem quad_cusp (h : Boundary e w) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 63) := ⟨⟨0, 1, by decide⟩⟩
  have per : Periods 63 := periods_pending.2.2.2.2.2.1
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  intro γ
  have hm (i j : ZMod 63) : constantTermAt (k := 2) γ ((series i).mul (series j)) =
      constantTermAt γ (series i) * constantTermAt γ (series j) :=
    constantTermAt_mul γ _ _
  simp only [quad, map_sum, map_smul, smul_eq_mul, hm]
  have hu (t : Fin 180) : IsUnit (e t).1 := IsUnit.of_mul_eq_one _ (h.rows t).1
  by_cases hc : ¬ IsUnit (γ 1 0 : ZMod 63)
  · rw [cancellation h γ hc]
    obtain ⟨d,k,hk⟩ := per _ hc
    let a := (γ 0 0 : ZMod 63)
    let r := ((63 : ℕ) : ℂ)⁻¹ * d
    have hcst (x : ZMod 63) :
        ((63 : ℕ) : ℂ)⁻¹ * (betaSum x a (γ 1 0) : ℂ) = r * beta (x * (a*k)) := by
      rw [betaSum, hk, Int.cast_mul, ← mul_assoc, mul_assoc x]
    have he (t : Fin 180) :
        (w t : ℂ) * (((63 : ℕ) : ℂ)⁻¹ * (betaSum (e t).1 a (γ 1 0) : ℂ) *
          (((63 : ℕ) : ℂ)⁻¹ * (betaSum (e t).2 a (γ 1 0) : ℂ))) =
        r ^ 2 * ((w t * (beta ((e t).1 * (a*k)) * beta ((e t).2 * (a*k))) : ℤ) : ℂ) := by
      rw [hcst, hcst]
      simp only [Int.cast_mul]
      ring
    refine (Finset.sum_congr rfl (fun t _ => he t)).trans ?_
    rw [← Finset.mul_sum, ← Int.cast_sum, h.atInfinity, Int.cast_zero, mul_zero]
  · replace hc := not_not.mp hc
    let x := -(γ 1 0 : ZMod 63)⁻¹
    let a := -((63 : ℕ) : ℂ)⁻¹
    let f (t : Fin 180) := conv (poly (e t).1) (Mixed63.coeff (e t).2)
    have he (t : Fin 180) :
        (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
        a ^ 2 * ∑ k, ((w t * f t k : ℤ) : ℂ) * ZMod.stdAddChar (k * x) := by
      rw [constant_unit _ (hu t) _ hc, constant_mixed _ (h.rows t).2.1 (h.rows t).2.2 _ hc]
      change _ * (a * eval x _ * (a * eval x _)) = _
      rw [mul_mul_mul_comm a _ a, ← eval_conv, eval]
      simp only [f, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hz (k : ZMod 63) : ∑ t, ((w t * f t k : ℤ) : ℂ) = 0 := by
      rw [← Int.cast_sum, show ∑ t, w t * f t k = 0 from h.atZero k, Int.cast_zero]
    simp only [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero, mul_zero]

#print axioms quad_cusp

end
end Paper60.OggPort.Scan.Eisen.MixedCusp
