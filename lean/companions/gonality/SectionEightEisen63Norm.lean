import SectionEightEisenTrace
import SectionEightEisenCycle
import SectionEightEisenPeriods
import SectionEightEisen63Masks
import SectionEightEisen63ABoundary
import SectionEightEisen63BBoundary
import SectionEightEisen63ACoefficients
import SectionEightEisen63BCoefficients
import SectionEightEisen63AOperators
import SectionEightEisen63BOperators

/-! # The norm of T₂ on the two level-63 cusp spaces

We work directly on weight-two cusp forms for ΓΔ. Each certificate gives
a stable span of twelve forms. The Petersson trace inequality on this span
bounds the trace on the whole space, without using a dimension formula or
a comparison with the character scan.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open CongruenceSubgroup Eta

noncomputable section

/-- Real part of the trace of ⟨2⟩⁻¹ T₂² on S₂(ΓΔ(63)). -/
def normTrace63 (G : Subgroup (ZMod 63)ˣ) : ℝ :=
  (LinearMap.trace ℂ (SH (gammaDelta 63 G))
    (sumSqOp (gamma1_le_gammaDelta 63 G) (gammaDelta_le_gamma0 63 G)
      2 (by decide))).re

/-- Apply the invariant-span argument of SectionEightEisenTrace at level 63.
The numerical hypotheses refer to the unscaled integral Fourier coefficients. -/
private theorem bound63 {m : ℕ} (hv : validB 63 m = true)
    (hb : psiB 63 * (Nat.totient 63 / sizeB 63 m) ≤ 6 * 48)
    (e : Fin 144 → Pair 63) (w : Fin 12 → Fin 144 → ℤ)
    (bc : ∀ i, UnitRow.Boundary e (w i))
    (hi : ∀ i, Invariant (maskSub m hv) e (w i))
    (q : Fin 12 → ℕ → ℤ) (hq : ∀ i (n : Fin 97), jet e (w i) n = q i n)
    (degrees : Fin 12 → ℕ) (hdeg : ∀ i, degrees i ≤ 96)
    (W A D : Matrix (Fin 12) (Fin 12) ℤ)
    (hpiv : ∀ i j, ∑ k, W i k * q j (degrees k) = if i = j then 63504 else 0)
    (hA : ∀ i (n : Fin 49),
      q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
        ∑ j, A j i * q j n)
    (hD : ∀ i (n : Fin 49), jet (dilate e 2) (w i) n = ∑ j, D j i * q j n)
    (ht : (D * A * A).trace = 30) :
    (30 : ℝ) ≤ normTrace63 (maskSub m hv) := by
  let : Nontrivial (ZMod 63) := ⟨⟨0, 1, by decide⟩⟩
  let G := maskSub m hv
  have cusp_mem (i : Fin 12) :=
    UnitRow.quad_cusp UnitRow.periods_pending.2.2.2.2.2.1 (bc i)
  let F (i : Fin 12) : Space G := Eisen.form (cusp_mem i) (hi i)
  have he (i : Fin 12) (n : ℕ) (hn : n ≤ 96) : coeff G n (F i) = (q i n : ℂ) :=
    (Eisen.coeff_form (cusp_mem i) (hi i) n).trans (congrArg Int.cast (hq i ⟨n, by omega⟩))
  have hli : LinearIndependent ℂ F :=
    independent_of_coeff F degrees (fun i j => q i (degrees j)) (fun i j => he i _ (hdeg j))
      W (by decide : (63504 : ℤ) ≠ 0) hpiv
  have hbound : (gammaDelta 63 G).index ≤ 6 * 48 := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    exact hb
  have hcop : Nat.Coprime 2 63 := by decide
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod 63) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod 63) = 32 := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu]
    decide
  have htrace : (((D * A * A).trace : ℤ) : ℝ) = 30 := by rw [ht]; norm_num
  rw [← htrace]
  apply matrix_trace_bound hcop F hli D A
  · intro i
    apply eq_of_coeff hbound
    intro n hn
    rw [coeff_hecke Nat.prime_two hcop, he i _ (by omega)]
    have hd : coeff G (n / 2) (diamond G u (F i)) =
        (jet (dilate e 32) (w i) (n / 2) : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, hv']
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    exact_mod_cast hA i ⟨n, by omega⟩
  · intro i
    apply eq_of_coeff hbound
    intro n hn
    have hd : coeff G n (diamond G u⁻¹ (F i)) = (jet (dilate e 2) (w i) n : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, inv_inv, hu]
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    exact_mod_cast hD i ⟨n, by omega⟩

/-- The strict classical trace test for one subgroup at the good prime 2. -/
def Strict63 (G : Subgroup (ZMod 63)ˣ) : Prop :=
  let z := LinearMap.trace ℂ (SH (gammaDelta 63 G))
    (sumSqOp (gamma1_le_gammaDelta 63 G) (gammaDelta_le_gamma0 63 G)
      2 (by decide))
  ((2 : ℝ) + 1)^2 < z.re ∧ z.im = 0

private theorem strict_of_bound {G : Subgroup (ZMod 63)ˣ}
    (h : (30 : ℝ) ≤ normTrace63 G) : Strict63 G :=
  ⟨lt_of_lt_of_le (by norm_num : ((2 : ℝ) + 1)^2 < 30) h,
    (trace_le_sumSq (dvd_refl 63) (gamma1_le_gammaDelta 63 G)
      (gammaDelta_le_gamma0 63 G) Nat.prime_two (by decide)).2⟩

namespace Level63A

theorem invariant (hv : validB 63 0x4490014002800922 = true) (i : Fin 12) :
    Invariant (maskSub _ hv) e (w i) :=
  invariant_cycle (r := 6) hv e (w i) 11 Arithmetic63.forward Arithmetic63.prev
    generates Arithmetic63.cycle rotates (weights i)

theorem boundary (i : Fin 12) : UnitRow.Boundary e (w i) :=
  ⟨units, atInfinity i, atZero i⟩

theorem norm_trace : (30 : ℝ) ≤ normTrace63 (maskSub _ valid) :=
  bound63 valid sturm e w boundary (invariant valid) q expanded degrees degree_bound
    W A D pivots heckeChecked diamondChecked traceChecked

theorem strict_trace : Strict63 (maskSub _ valid) := strict_of_bound norm_trace

#print axioms invariant
#print axioms boundary
#print axioms norm_trace
#print axioms strict_trace
end Level63A

namespace Level63B

theorem invariant (hv : validB 63 0x6880800180010116 = true) (i : Fin 12) :
    Invariant (maskSub _ hv) e (w i) :=
  invariant_cycle (r := 6) hv e (w i) 2 Arithmetic63.forward Arithmetic63.prev
    generates Arithmetic63.cycle rotates (weights i)

theorem boundary (i : Fin 12) : UnitRow.Boundary e (w i) :=
  ⟨units, atInfinity i, atZero i⟩

theorem norm_trace : (30 : ℝ) ≤ normTrace63 (maskSub _ valid) :=
  bound63 valid sturm e w boundary (invariant valid) q expanded degrees degree_bound
    W A D pivots heckeChecked diamondChecked traceChecked

theorem strict_trace : Strict63 (maskSub _ valid) := strict_of_bound norm_trace

#print axioms invariant
#print axioms boundary
#print axioms norm_trace
#print axioms strict_trace
end Level63B

end
end Paper60.OggPort.Scan.Eisen
