import SectionEightMixedLevels
import SectionEightMixedCM
import SectionEightEisenExact
import SectionEightEisenCycle

/-! # Trace bounds and exact traces at 2 from mixed Eisenstein products -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open CongruenceSubgroup Eta

/-- Identify the operator matrices through the Sturm bound. The selected
Fourier coefficients prove independence and the genus proves spanning. -/
theorem span_trace {N m d s b : ℕ} [NeZero N]
    {pivot : ℤ} {tr : ℝ}
    (hv : validB N m = true) (hp2 : ¬ 2 ∣ N) (inv : ZMod N) (hinv : 2 * inv = 1)
    (hb : psiB N * (Nat.totient N / sizeB N m) ≤ 6 * b)
    (e : Fin s → Pair N) (w : Fin d → Fin s → ℤ)
    (cusp_mem : ∀ i, quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _)
    (hi : ∀ i, Invariant (maskSub m hv) e (w i))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i (n : Fin (2*b+1)), jet e (w i) n = q i n)
    (degrees : Fin d → ℕ) (hdeg : ∀ i, degrees i ≤ 2*b)
    (W A D : Matrix (Fin d) (Fin d) ℤ)
    (hp : pivot ≠ 0)
    (hpiv : ∀ i j, ∑ k, W i k * q j (degrees k) = if i = j then pivot else 0)
    (hA : ∀ i (n : Fin (b+1)),
      q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e inv) (w i) (n.val / 2) else 0) =
        ∑ j, A j i * q j n)
    (hD : ∀ i (n : Fin (b+1)), jet (dilate e 2) (w i) n = ∑ j, D j i * q j n)
    (htrace : (((D * A * A).trace : ℤ) : ℝ) = tr) :
    tr ≤ fullTrace (maskSub m hv) 2 hp2 ∧
    (Module.finrank ℂ (Space (maskSub m hv)) = d → fullTrace (maskSub m hv) 2 hp2 = tr) := by
  rw [trace_comparison]
  let G := maskSub m hv
  let F (i : Fin d) : Space G := Eisen.form (cusp_mem i) (hi i)
  have he (i : Fin d) (n : ℕ) (hn : n ≤ 2*b) : coeff G n (F i) = (q i n : ℂ) :=
    (Eisen.coeff_form (cusp_mem i) (hi i) n).trans (congrArg Int.cast (hq i ⟨n, by omega⟩))
  have hli : LinearIndependent ℂ F :=
    independent_of_coeff F degrees (fun i j => q i (degrees j)) (fun i j => he i _ (hdeg j))
      W hp hpiv
  have hbound : (gammaDelta N G).index ≤ 6 * b := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    exact hb
  have hcop : Nat.Coprime 2 N := Nat.prime_two.coprime_iff_not_dvd.mpr hp2
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod N) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod N) = inv := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu]
    exact hinv.symm
  have act (i : Fin d) : hecke G 2 (F i) = ∑ j, (A j i : ℂ) • F j := by
    apply eq_of_coeff hbound
    intro n hn
    rw [coeff_hecke Nat.prime_two hcop, he i _ (by omega)]
    have hd : coeff G (n / 2) (diamond G u (F i)) =
        (jet (dilate e inv) (w i) (n / 2) : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, hv']
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    exact_mod_cast hA i ⟨n, by omega⟩
  have dia (i : Fin d) : diamond G u⁻¹ (F i) = ∑ j, (D j i : ℂ) • F j := by
    apply eq_of_coeff hbound
    intro n hn
    have hd : coeff G n (diamond G u⁻¹ (F i)) = (jet (dilate e 2) (w i) n : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, inv_inv, hu]
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    exact_mod_cast hD i ⟨n, by omega⟩
  refine ⟨htrace ▸ matrix_trace_bound hcop F hli D A act dia, fun hrank => ?_⟩
  have hd : Fintype.card (Fin d) = Module.finrank ℂ (Space G) := by
    rw [hrank, Fintype.card_fin]
  exact (matrix_trace_exact hcop F hli hd D A act dia).trans htrace

#print axioms span_trace

end Paper60.OggPort.Scan.Eisen
