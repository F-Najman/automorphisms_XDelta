import Batteries.Tactic.OpenPrivate
import SectionEightEisen63Constants
import SectionEightMixedArithmetic

/-! # The constant term for a nonzero row index

Allow a noninvertible index by supplying the sums over fibers of
multiplication by that index. The cotangent computation only needs
the lower-left entry to be invertible.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

namespace MixedCusp

variable {N : ℕ} [NeZero N]

open UnitRow
open private Paper60.OggPort.Scan.Eisen.MixedCusp.row_transform from SectionEightEisen63Constants

private theorem eval_fiber (i x : ZMod N) (f : ZMod N → ℤ)
    (hf : ∀ k, f k = ∑ r : ZMod N, if r*i = k then offset r - N else 0) :
    eval x f = ∑ r : ZMod N, ((offset r : ℂ) - N) * ZMod.stdAddChar (r * (i * x)) := by
  simp only [eval, hf, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp [apply_ite Int.cast, ite_mul, mul_assoc]

theorem constant_of_fiber [Nontrivial (ZMod N)] (i : ZMod N) (hi : i ≠ 0)
    (f : ZMod N → ℤ) (hf : ∀ k, f k = ∑ r : ZMod N, if r*i = k then offset r - N else 0)
    (γ : SL(2, ℤ))
    (hc : IsUnit (γ 1 0 : ZMod N)) :
    constantTermAt γ (series i) =
      -(N : ℂ)⁻¹ * eval (-(γ 1 0 : ZMod N)⁻¹) f := by
  let c := (γ 1 0 : ZMod N)
  let a := (γ 0 0 : ZMod N)
  have hraw : constantTermAt γ (raw i) = constantTermAt γ (weightedE1MF (row i)) := by
    simp only [constantTermAt_eq_valueAtInfty, coe_translate, coe_raw, coe_weightedE1MF]
  rw [series, map_smul, smul_eq_mul, hraw, constantTermAt_weightedE1MF]
  let b := i * -c⁻¹
  have hc' : c⁻¹ * c = 1 := ZMod.inv_mul_of_unit _ hc
  have hn : c⁻¹ ≠ 0 := (IsUnit.of_mul_eq_one _ hc').ne_zero
  have hb : b ≠ 0 := by
    intro hz
    apply hi
    simpa [b, mul_assoc, hc'] using congrArg (fun z => z * (-c)) hz
  have hs : (∑ j : ZMod N, π * cot (π * (j.val / N)) *
      (row i ![-(j * c), j * a] - (N : ℂ)⁻¹ *
        ∑ y, row i y * ZMod.stdAddChar (j * (y 0 * a + y 1 * c)))) =
      π * cot (π * (b.val / N)) := by
    rw [Finset.sum_eq_single b]
    · rw [Paper60.OggPort.Scan.Eisen.MixedCusp.row_transform _ _ _ _ hc hb]
      have h : -(b * c) = i := by simp [b, mul_assoc, hc']
      simp [row, h]
    · intro j _ hj
      by_cases hj0 : j = 0
      · simp [hj0, Complex.cot_eq_cos_div_sin]
      have hn : -(j * c) ≠ i := by
        intro he
        apply hj
        rw [show b = i * -c⁻¹ from rfl, ← he]
        simp [mul_assoc, ZMod.mul_inv_of_unit c hc]
      rw [Paper60.OggPort.Scan.Eisen.MixedCusp.row_transform _ _ _ _ hc hj0]
      simp [row, hn]
    · simp
  rw [hs, TauCeti.pi_mul_cot_pi_mul_val_div_eq_sum N hb]
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
  simp only [hb, ite_false, Nat.cast_zero] at h
  have he : eval (-c⁻¹) f =
      (N : ℂ) + 2 * ∑ k : ZMod N, (k.val : ℂ) * ZMod.stdAddChar (k * b) := by
    rw [eval_fiber _ _ _ hf]
    change (∑ k : ZMod N, ((offset k : ℂ) - N) * ZMod.stdAddChar (k * b)) = _
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]
    have hz : (N : ℂ) = ∑ k : ZMod N, if k = 0 then (N : ℂ) else 0 := by simp
    rw [Finset.mul_sum, hz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0 <;> simp [hk, offset]
    ring
  rw [he, scalar]
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [I_ne_zero]

#print axioms constant_of_fiber

end MixedCusp
end
end Paper60.OggPort.Scan.Eisen
