import SectionEightEisenstein

/-! # Weight-one constants at the cusps with nonunit lower-left entry

At composite level the lower-left residue can be nonzero without being a
unit. On unit rows the cotangent term still vanishes at all such cusps.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

variable {N : ℕ} [NeZero N]

def betaSum (i a c : ZMod N) : ℤ := ∑ y, beta (i*a + y*c)

theorem constant_nonunit (i : ZMod N) (hi : IsUnit i) (γ : SL(2, ℤ))
    (hc : ¬ IsUnit (γ 1 0 : ZMod N)) :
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
    exact hc (isUnit_of_mul_isUnit_right (he.symm ▸ hi : IsUnit ((-y*d - i*b)*c)))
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

theorem slash_series (i : ZMod N) (γ : SL(2, ℤ)) (hc : (γ 1 0 : ZMod N) = 0)
    (u : ZMod N) (hu : (γ 1 1 : ZMod N) * u = 1) :
    ⇑(series i) ∣[(1 : ℤ)] (mapGL ℝ γ) = ⇑(series (i * u)) := by
  simp only [series, FunLike.coe_smul, coe_raw]
  change ((scalar N)⁻¹ • weightedE1 (row i)) ∣[(1 : ℤ)] γ = _
  rw [ModularForm.SL_smul_slash, slash_row i γ hc u hu]

theorem constant_infty (i : ZMod N) (γ : SL(2, ℤ)) (hc : (γ 1 0 : ZMod N) = 0) :
    constantTermAt γ (series i) = (beta (i * (γ 0 0 : ZMod N)) : ℂ) := by
  have hd : (γ 1 1 : ZMod N) * (γ 0 0 : ZMod N) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod N) γ.property
    rw [Matrix.det_fin_two] at h
    push_cast at h
    rwa [mul_comm, ← sub_zero ((γ 0 0 : ZMod N) * _), ← mul_zero (γ 0 1 : ZMod N), ← hc]
  rw [constantTermAt_eq_valueAtInfty, coe_translate, slash_series i γ hc _ hd]
  let j := i * (γ 0 0 : ZMod N)
  have he (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) :
      valueAtInfty ⇑f = constantTermAt 1 f := by
    rw [constantTermAt_eq_valueAtInfty, coe_translate, map_one, SlashAction.slash_one]
  rw [he, series, map_smul, smul_eq_mul, ← he, coe_raw, row_constant, inv_mul_cancel_left₀ (scalar_ne_zero N)]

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

variable {s : ℕ}

abbrev Pair (N : ℕ) := ZMod N × ZMod N

def quad (e : Fin s → Pair N) (w : Fin s → ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  ∑ t, (w t : ℂ) • ((series (e t).1).mul (series (e t).2))

def dilate (e : Fin s → Pair N) (u : ZMod N) : Fin s → Pair N :=
  fun t => ((e t).1 * u, (e t).2 * u)

namespace UnitRow

def offset (k : ZMod N) : ℤ := if k = 0 then N else 2 * (k.val : ℤ)
def poly (i k : ZMod N) : ℤ := offset (k * i⁻¹) - N

def eval (x : ZMod N) (f : ZMod N → ℤ) : ℂ :=
  ∑ k, (f k : ℂ) * ZMod.stdAddChar (k * x)

theorem constant_unit [Nontrivial (ZMod N)] (i : ZMod N) (hi : IsUnit i) (γ : SL(2, ℤ))
    (hc : IsUnit (γ 1 0 : ZMod N)) :
    constantTermAt γ (series i) =
      -(N : ℂ)⁻¹ * eval (-(γ 1 0 : ZMod N)⁻¹) (poly i) := by
  let c := (γ 1 0 : ZMod N)
  let a := (γ 0 0 : ZMod N)
  have hraw : constantTermAt γ (raw i) = constantTermAt γ (weightedE1MF (row i)) := by
    simp only [constantTermAt_eq_valueAtInfty, coe_translate, coe_raw, coe_weightedE1MF]
  rw [series, map_smul, smul_eq_mul, hraw, constantTermAt_weightedE1MF]
  let b := i * -c⁻¹
  have hc' : c⁻¹ * c = 1 := ZMod.inv_mul_of_unit _ hc
  have hn : c⁻¹ ≠ 0 := (IsUnit.of_mul_eq_one _ hc').ne_zero
  have hb : b ≠ 0 := fun h => (neg_ne_zero.mpr hn)
    (hi.mul_right_inj.mp (by simpa [b] using h : i * -c⁻¹ = i * 0))
  have hs : (∑ j : ZMod N, π * cot (π * (j.val / N)) *
      (row i ![-(j * c), j * a] - (N : ℂ)⁻¹ *
        ∑ y, row i y * ZMod.stdAddChar (j * (y 0 * a + y 1 * c)))) =
      π * cot (π * (b.val / N)) := by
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
  rw [hs, TauCeti.pi_mul_cot_pi_mul_val_div_eq_sum N hb]
  have he : eval (-c⁻¹) (fun k => offset (k * i⁻¹)) =
      (N : ℂ) + 2 * ∑ k : ZMod N, (k.val : ℂ) * ZMod.stdAddChar (k * b) := by
    rw [eval, ← Equiv.sum_comp (Units.mulRight hi.unit)]
    simp only [Units.mulRight_apply, IsUnit.unit_spec, mul_assoc, ZMod.mul_inv_of_unit i hi, mul_one, ← show b = i * -c⁻¹ from rfl]
    have hz : (N : ℂ) = ∑ k : ZMod N, if k = 0 then (N : ℂ) else 0 := by simp
    rw [Finset.mul_sum, hz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0 <;> simp [hk, offset]
    ring
  have he' : eval (-c⁻¹) (poly i) = eval (-c⁻¹) (fun k => offset (k * i⁻¹)) := by
    have h := AddChar.sum_mulShift (-c⁻¹) (ZMod.isPrimitive_stdAddChar N)
    have h' : -c⁻¹ ≠ 0 := neg_ne_zero.mpr hn
    simp only [h', ite_false, Nat.cast_zero] at h
    simp only [eval, poly, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h, mul_zero, sub_zero]
  rw [he', he, scalar]
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [I_ne_zero]

/-- Cyclic convolution of the two boundary polynomials. -/
def conv (f g : ZMod N → ℤ) (u : ZMod N) : ℤ := ∑ k, f k * g (u - k)

theorem eval_conv (x : ZMod N) (f g : ZMod N → ℤ) :
    eval x (conv f g) = eval x f * eval x g := by
  simp only [eval, conv, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addLeft i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, add_mul, AddChar.map_add_eq_mul]
  ring

structure Boundary (e : Fin s → Pair N) (w : Fin s → ℤ) : Prop where
  units : ∀ t, (e t).1 * (e t).1⁻¹ = 1 ∧ (e t).2 * (e t).2⁻¹ = 1
  atInfinity : ∀ a : ZMod N, ∑ t, w t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0
  atZero : ∀ k : ZMod N, ∑ t, w t * conv (poly (e t).1) (poly (e t).2) k = 0

/-- An arithmetic identity, independent of the quadratic expression.
The nonunit translates have the same shape as beta, with a scaled index. -/
def Periods (N : ℕ) [NeZero N] : Prop :=
  ∀ c : ZMod N, ¬ IsUnit c → ∃ (d : ℤ) (k : ZMod N),
    ∀ x : ZMod N, (∑ y, beta (x+y*c)) = d * beta (x*k)

theorem quad_cusp [Nontrivial (ZMod N)] (per : Periods N) {e : Fin s → Pair N} {w : Fin s → ℤ} (h : Boundary e w) :
    quad e w ∈ cuspFormSubmodule _ _ := by
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  intro γ
  have hm (i j : ZMod N) : constantTermAt (k := 2) γ ((series i).mul (series j)) =
      constantTermAt γ (series i) * constantTermAt γ (series j) :=
    constantTermAt_mul γ _ _
  simp only [quad, map_sum, map_smul, smul_eq_mul, hm]
  have hu (t : Fin s) : IsUnit (e t).1 ∧ IsUnit (e t).2 :=
    ⟨IsUnit.of_mul_eq_one _ (h.units t).1, IsUnit.of_mul_eq_one _ (h.units t).2⟩
  by_cases hc : ¬ IsUnit (γ 1 0 : ZMod N)
  · obtain ⟨d,k,hk⟩ := per _ hc
    let a := (γ 0 0 : ZMod N)
    let r := (N : ℂ)⁻¹ * d
    have hcst (x : ZMod N) (hx : IsUnit x) :
        constantTermAt γ (series x) = r * beta (x * (a*k)) := by
      rw [constant_nonunit x hx γ hc, betaSum, hk, Int.cast_mul, ← mul_assoc, mul_assoc x]
    have he (t : Fin s) :
        (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
        r ^ 2 * ((w t * (beta ((e t).1 * (a*k)) * beta ((e t).2 * (a*k))) : ℤ) : ℂ) := by
      rw [hcst _ (hu t).1, hcst _ (hu t).2]
      simp only [Int.cast_mul]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, ← Int.cast_sum, h.atInfinity, Int.cast_zero, mul_zero]
  · replace hc := not_not.mp hc
    let x := -(γ 1 0 : ZMod N)⁻¹
    let a := -(N : ℂ)⁻¹
    let f (t : Fin s) := conv (poly (e t).1) (poly (e t).2)
    have he (t : Fin s) :
        (w t : ℂ) * (constantTermAt γ (series (e t).1) * constantTermAt γ (series (e t).2)) =
        a ^ 2 * ∑ k, ((w t * f t k : ℤ) : ℂ) * ZMod.stdAddChar (k * x) := by
      rw [constant_unit _ (hu t).1 _ hc, constant_unit _ (hu t).2 _ hc]
      change _ * (a * eval x _ * (a * eval x _)) = _
      rw [mul_mul_mul_comm a _ a, ← eval_conv, eval]
      simp only [f, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hz (k : ZMod N) : ∑ t, ((w t * f t k : ℤ) : ℂ) = 0 := by
      rw [← Int.cast_sum, show ∑ t, w t * f t k = 0 from h.atZero k, Int.cast_zero]
    simp only [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero, mul_zero]

end UnitRow
#print axioms UnitRow.quad_cusp
#print axioms constant_nonunit
#print axioms UnitRow.constant_unit
end
end Paper60.OggPort.Scan.Eisen
