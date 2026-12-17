import SectionEightEisenExact
import SectionEightEisenPeriods
import SectionEightEisen81Boundary
import SectionEightEisen81First
import SectionEightEisen81Middle
import SectionEightEisen81Last
import SectionEightEisen81Operators

/-! # The trace at 2 for the order-18 subgroup of level 81 -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level81H18
open Level81Orbit
open CongruenceSubgroup IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open Eta

theorem rank (hv : validB 81 1220754839376024763499778 = true) :
    Module.finrank ℂ (Eta.Space (maskSub _ hv)) = 10 := by
  rw [dimension]
  have hg := twelve_mul_genus_maskSub _ hv
  let m := 1220754839376024763499778
  let d := Nat.totient 81 / sizeB 81 m
  have calc81 : 3 * (e2B 81 m * d) + 4 * (e3B 81 m * d) +
      6 * cuspB 81 m (sizeB 81 m) + 120 = 12 + psiB 81 * d := by decide +kernel
  dsimp only [d,m] at calc81
  omega

theorem expanded (i : Fin 10) (n : Fin 109) : jet e (w i) n = q i n := by
  by_cases lo : n.val < 60
  · exact expanded0 i n lo
  by_cases mid : n.val < 84
  · exact expanded60 i n (by omega) mid
  exact expanded84 i n (by omega)

/-- The ten forms exhaust the cusp space, so the matrix trace is exact. -/
theorem trace81 (hv : validB 81 1220754839376024763499778 = true) :
    fullTrace (maskSub _ hv) 2 (by decide) = 18 := by
  let : Nontrivial (ZMod 81) := ⟨⟨0, 1, by decide⟩⟩
  let G := maskSub _ hv
  have bc (i : Fin 10) := UnitRow.quad_cusp UnitRow.periods_pending.2.2.2.2.2.2 (boundary i)
  let F (i : Fin 10) : Space G := Eisen.form (bc i) (invariant hv i)
  have he (i : Fin 10) (n : ℕ) (hn : n ≤ 108) : coeff G n (F i) = (q i n : ℂ) := by
    exact (Eisen.coeff_form (bc i) (invariant hv i) n).trans (congrArg Int.cast (expanded i ⟨n, by omega⟩))
  have hdeg : ∀ j, degrees j ≤ 108 := by decide +kernel
  have hli : LinearIndependent ℂ F := by
    refine independent_of_coeff F degrees (fun i j => q i (degrees j)) (fun i j => he i _ (hdeg j))
      1 (show (78732 : ℤ) ≠ 0 by decide) ?_
    simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots
  have hbound : (gammaDelta 81 G).index ≤ 6 * 54 := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    decide +kernel
  have hcop : Nat.Coprime 2 81 := by decide
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod 81) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod 81) = 41 := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu]
    decide
  rw [trace_comparison]
  have hd : Fintype.card (Fin 10) = Module.finrank ℂ (Space G) := by rw [rank hv, Fintype.card_fin]
  refine (matrix_trace_exact hcop F hli hd D A ?_ ?_).trans (by rw [traceChecked]; norm_num)
  · intro i
    apply eq_of_coeff hbound
    intro n hn
    rw [coeff_hecke Nat.prime_two hcop, he i _ (by omega)]
    have hd : coeff G (n / 2) (diamond G u (F i)) =
        (jet (dilate e 41) (w i) (n / 2) : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, hv']
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    have h := heckeChecked i ⟨n, by omega⟩
    exact_mod_cast h
  · intro i
    apply eq_of_coeff hbound
    intro n hn
    have hd : coeff G n (diamond G u⁻¹ (F i)) = (jet (dilate e 2) (w i) n : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, inv_inv, hu]
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    exact_mod_cast diamondChecked i ⟨n, by omega⟩

theorem trace81_eq :
    fullTrace (maskSub _ Level81Orbit.valid) 2 (by decide) = 18 :=
  trace81 Level81Orbit.valid

#print axioms rank
#print axioms expanded
#print axioms trace81
#print axioms trace81_eq

end Paper60.OggPort.Scan.Eisen.Level81H18
