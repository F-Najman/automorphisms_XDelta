import SectionEightEisenExact
import SectionEightEisen63Modular
import SectionEightEisen63MixedMasks
import SectionEightEisen63Cusp
import SectionEightEisen63C
import SectionEightEisen63D

/-! # Exact traces on the two mixed level-63 bases

The number of independent forms equals the genus in each case.
Consequently the two matrices act on a basis of the entire cusp space.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000

namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open CongruenceSubgroup Eta

noncomputable section

/-- Identify the real trace of the inverse diamond times T₂² on a basis. -/
theorem mixed_trace63 {m d : ℕ} {pivot : ℤ} {tr : ℝ} (hv : validB 63 m = true)
    (hb : psiB 63 * (Nat.totient 63 / sizeB 63 m) ≤ 6 * 48)
    (e : Fin 180 → Pair 63) (w : Fin d → Fin 180 → ℤ)
    (hrank : Module.finrank ℂ (Space (maskSub m hv)) = d)
    (bc : ∀ i, MixedCusp.Boundary e (w i))
    (hi : ∀ i, Invariant (maskSub m hv) e (w i))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i (n : Fin 97), jet e (w i) n = q i n)
    (degrees : Fin d → ℕ) (hdeg : ∀ i, degrees i ≤ 96)
    (W A D : Matrix (Fin d) (Fin d) ℤ)
    (hp : pivot ≠ 0)
    (hpiv : ∀ i j, ∑ k, W i k * q j (degrees k) = if i = j then pivot else 0)
    (hA : ∀ i (n : Fin 49),
      q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
        ∑ j, A j i * q j n)
    (hD : ∀ i (n : Fin 49), jet (dilate e 2) (w i) n = ∑ j, D j i * q j n)
    (htrace : (((D * A * A).trace : ℤ) : ℝ) = tr) :
    normTrace63 (maskSub m hv) = tr := by
  let : Nontrivial (ZMod 63) := ⟨⟨0, 1, by decide⟩⟩
  let G := maskSub m hv
  have cusp_mem (i : Fin d) := MixedCusp.quad_cusp (bc i)
  let F (i : Fin d) : Space G := Eisen.form (cusp_mem i) (hi i)
  have he (i : Fin d) (n : ℕ) (hn : n ≤ 96) : coeff G n (F i) = (q i n : ℂ) :=
    (Eisen.coeff_form (cusp_mem i) (hi i) n).trans (congrArg Int.cast (hq i ⟨n, by omega⟩))
  have hli : LinearIndependent ℂ F :=
    independent_of_coeff F degrees (fun i j => q i (degrees j)) (fun i j => he i _ (hdeg j))
      W hp hpiv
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
  have hd : Fintype.card (Fin d) = Module.finrank ℂ (Space G) := by
    rw [hrank, Fintype.card_fin]
  refine (matrix_trace_exact hcop F hli hd D A ?_ ?_).trans htrace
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

#print axioms mixed_trace63

namespace Level63C

theorem rank (hv : validB 63 0x40840a0420502102 = true) :
    Module.finrank ℂ (Space (maskSub _ hv)) = 13 := by
  rw [dimension, ← Kernel.genusB_eq hv]
  decide +kernel

theorem invariant (hv : validB 63 0x40840a0420502102 = true) (i : Fin 13) :
    Invariant (maskSub _ hv) e (w i) :=
  invariant_cycle (r := 6) hv e (w i) 13 Mixed63.forward Mixed63.prev
    generates Mixed63.cycle rotates (weights i)

theorem mem_rows : (0x40840a0420502102, 12) ∈ rows63 := by decide +kernel

#print axioms rank
#print axioms invariant
#print axioms mem_rows

end Level63C

namespace Level63D

theorem rank (hv : validB 63 0x40a05020040a0502 = true) :
    Module.finrank ℂ (Space (maskSub _ hv)) = 17 := by
  rw [dimension, ← Kernel.genusB_eq hv]
  decide +kernel

theorem invariant (hv : validB 63 0x40a05020040a0502 = true) (i : Fin 17) :
    Invariant (maskSub _ hv) e (w i) :=
  invariant_cycle (r := 6) hv e (w i) 10 Mixed63.forward Mixed63.prev
    generates Mixed63.cycle rotates (weights i)

theorem mem_rows : (0x40a05020040a0502, 12) ∈ rows63 := by decide +kernel

#print axioms rank
#print axioms invariant
#print axioms mem_rows

end Level63D

end
end Paper60.OggPort.Scan.Eisen
