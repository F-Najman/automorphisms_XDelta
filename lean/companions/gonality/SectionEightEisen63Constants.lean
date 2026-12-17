import SectionEightEisen63Fiber
import SectionEightEisenUnit

/-! # Weight-one constants for the mixed products at level 63

When the lower-left residue does not divide the index, only the beta
term survives. For a unit lower-left residue, push the cotangent
coefficients forward along multiplication by the nonzero index.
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

theorem constant_of_not_dvd (i : ZMod N) (γ : SL(2, ℤ))
    (hc : ¬ (γ 1 0 : ZMod N) ∣ i) :
    constantTermAt γ (series i) =
      (N : ℂ)⁻¹ * (betaSum i (γ 0 0) (γ 1 0) : ℂ) := by
  let a := (γ 0 0 : ZMod N)
  let b := (γ 0 1 : ZMod N)
  let c := (γ 1 0 : ZMod N)
  let d := (γ 1 1 : ZMod N)
  have hn (y : ZMod N) : i*a + y*c ≠ 0 := by
    intro hy
    have h := congrArg (Int.cast : ℤ → ZMod N) γ.property
    rw [Matrix.det_fin_two] at h
    push_cast at h
    change a*d - b*c = 1 at h
    have he : (-y*d - i*b)*c = i := by
      linear_combination i*h - d*hy
    exact hc ⟨_, he.symm.trans (mul_comm _ _)⟩
  have hs : weightedE1 (row i) ∣[(1 : ℤ)] mapGL ℝ γ = weightedE1 (row i) ∣[(1 : ℤ)] γ :=
    (SL_slash _ γ).symm
  rw [series, map_smul, smul_eq_mul, constantTermAt_eq_valueAtInfty, coe_translate,
    coe_raw, hs, valueAtInfty_weightedE1_slash]
  let G := (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))
  have hG : ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) * G = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  rw [← Matrix.SpecialLinearGroup.sum_comp_vecMul _ (γ : SL(2, ZMod N))]
  unfold G at hG
  simp only [Matrix.vecMul_vecMul, hG, Matrix.vecMul_one]
  rw [← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have mapγ (j k : Fin 2) : (γ : SL(2, ZMod N)) j k = (γ j k : ZMod N) := rfl
  simp only [row, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, vecMul, dotProduct, Fin.sum_univ_two, mapγ]
  simp only [betaSum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [ZMod.val_eq_zero, beta, show i*(γ 0 0 : ZMod N) + y*(γ 1 0 : ZMod N) ≠ 0 from hn y,
    ite_false, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, scalar]
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [I_ne_zero]
  ring

private theorem row_transform (i c a j : ZMod N) (hc : IsUnit c) (hj : j ≠ 0) :
    ∑ y, row i y * ZMod.stdAddChar (j * (y 0 * a + y 1 * c)) = 0 := by
  rw [← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ y : ZMod N, ∑ x : ZMod N, (if x = i then (1 : ℂ) else 0) *
    ZMod.stdAddChar (j * (x * a + y * c))) = _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := AddChar.sum_mulShift (j * c) (ZMod.isPrimitive_stdAddChar N)
  have he : j * c ≠ 0 := fun h0 => hj (hc.mul_left_inj.mp (by simpa using h0 : j * c = 0 * c))
  simp only [he, ite_false, Nat.cast_zero] at h
  simp only [mul_add, show ∀ y, j * (y * c) = y * (j * c) from fun y => mul_left_comm _ _ _,
    AddChar.map_add_eq_mul, ← Finset.mul_sum, h, mul_zero]

open UnitRow

private theorem eval_coeff (i x : ZMod 63)
    (hi : i * i⁻¹ = 1 ∨ (i * 9 = 0 ∧ i * 3 ≠ 0)) :
    eval x (Mixed63.coeff i) = ∑ r : ZMod 63, ((offset r : ℂ) - 63) *
      ZMod.stdAddChar (r * (i * x)) := by
  simp only [eval, Mixed63.fiber i hi, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp [apply_ite Int.cast, ite_mul, mul_assoc, Arithmetic63.offset, offset]

local instance : Nontrivial (ZMod 63) := ⟨⟨0, 1, by decide⟩⟩

theorem constant_mixed (i : ZMod 63) (hi : i ≠ 0)
    (hr : i * i⁻¹ = 1 ∨ (i * 9 = 0 ∧ i * 3 ≠ 0)) (γ : SL(2, ℤ))
    (hc : IsUnit (γ 1 0 : ZMod 63)) :
    constantTermAt γ (series i) =
      -(63 : ℂ)⁻¹ * eval (-(γ 1 0 : ZMod 63)⁻¹) (Mixed63.coeff i) := by
  let c := (γ 1 0 : ZMod 63)
  let a := (γ 0 0 : ZMod 63)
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
  have hs : (∑ j : ZMod 63, π * cot (π * (j.val / (63 : ℕ))) *
      (row i ![-(j * c), j * a] - ((63 : ℕ) : ℂ)⁻¹ *
        ∑ y, row i y * ZMod.stdAddChar (j * (y 0 * a + y 1 * c)))) =
      π * cot (π * (b.val / (63 : ℕ))) := by
    rw [Finset.sum_eq_single b]
    · rw [row_transform _ _ _ _ hc hb]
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
      rw [row_transform _ _ _ _ hc hj0]
      simp [row, hn]
    · simp
  rw [hs, TauCeti.pi_mul_cot_pi_mul_val_div_eq_sum 63 hb]
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 63)
  simp only [hb, ite_false, Nat.cast_zero] at h
  have he : eval (-c⁻¹) (Mixed63.coeff i) =
      (63 : ℂ) + 2 * ∑ k : ZMod 63, (k.val : ℂ) * ZMod.stdAddChar (k * b) := by
    rw [eval_coeff _ _ hr]
    change (∑ k : ZMod 63, ((offset k : ℂ) - 63) * ZMod.stdAddChar (k * b)) = _
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]
    have hz : (63 : ℂ) = ∑ k : ZMod 63, if k = 0 then (63 : ℂ) else 0 := by simp
    rw [Finset.mul_sum, hz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0 <;> simp [hk, offset]
    ring
  rw [he, scalar]
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [I_ne_zero]

#print axioms constant_of_not_dvd
#print axioms constant_mixed

end MixedCusp
end
end Paper60.OggPort.Scan.Eisen
