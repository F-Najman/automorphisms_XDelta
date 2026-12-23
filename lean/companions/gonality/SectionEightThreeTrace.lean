import SectionEightMixedLevels
import SectionEightMixedCM
import SectionEightEisenExact
import SectionEightEisenCycle

/-! # Trace bounds and exact traces at good primes from mixed Eisenstein products -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open CongruenceSubgroup Eta

/-- Identify the operator matrices through the Sturm bound. The selected
Fourier coefficients prove independence and the genus proves spanning. -/
theorem span_at_prime {N m d s b p : ℕ} [NeZero N] [Fact p.Prime]
    {pivot : ℤ} {tr : ℝ}
    (hv : validB N m = true) (hgood : ¬ p ∣ N) (inv : ZMod N) (hinv : p * inv = 1)
    (hb : psiB N * (Nat.totient N / sizeB N m) ≤ 6 * b)
    (e : Fin s → Pair N) (w : Fin d → Fin s → ℤ)
    (cusp_mem : ∀ i, quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _)
    (hi : ∀ i, Invariant (maskSub m hv) e (w i))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i (n : Fin (p*b+1)), jet e (w i) n = q i n)
    (degrees : Fin d → ℕ) (hdeg : ∀ i, degrees i ≤ p*b)
    (W A D : Matrix (Fin d) (Fin d) ℤ)
    (hp : pivot ≠ 0)
    (hpiv : ∀ i j, ∑ k, W i k * q j (degrees k) = if i = j then pivot else 0)
    (hA : ∀ i (n : Fin (b+1)),
      q i (p * n.val) + (if p ∣ n.val then (p : ℤ) * jet (dilate e inv) (w i) (n.val / p) else 0) =
        ∑ j, A j i * q j n)
    (hD : ∀ i (n : Fin (b+1)), jet (dilate e p) (w i) n = ∑ j, D j i * q j n)
    (htrace : (((D * A * A).trace : ℤ) : ℝ) = tr) :
    tr ≤ fullTrace (maskSub m hv) p hgood ∧
    (Module.finrank ℂ (Space (maskSub m hv)) = d → fullTrace (maskSub m hv) p hgood = tr) := by
  rw [trace_comparison]
  let G := maskSub m hv
  let F (i : Fin d) : Space G := Eisen.form (cusp_mem i) (hi i)
  have he (i : Fin d) (n : ℕ) (hn : n ≤ p*b) : coeff G n (F i) = (q i n : ℂ) :=
    (Eisen.coeff_form (cusp_mem i) (hi i) n).trans (congrArg Int.cast (hq i ⟨n, by omega⟩))
  have hli : LinearIndependent ℂ F :=
    independent_of_coeff F degrees (fun i j => q i (degrees j)) (fun i j => he i _ (hdeg j))
      W hp hpiv
  have hbound : (gammaDelta N G).index ≤ 6 * b := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    exact hb
  have hcop : Nat.Coprime p N := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgood
  let u := ZMod.unitOfCoprime p hcop
  have hu : (u : ZMod N) = p := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod N) = inv := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu]
    exact hinv.symm
  have act (i : Fin d) : hecke G p (F i) = ∑ j, (A j i : ℂ) • F j := by
    apply eq_of_coeff hbound
    intro n hn
    rw [coeff_hecke (Fact.out : p.Prime) hcop, he i _ (Nat.mul_le_mul_left p hn)]
    have hd : coeff G (n / p) (diamond G u (F i)) =
        (jet (dilate e inv) (w i) (n / p) : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, hv']
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (hn.trans (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos))]
    exact_mod_cast hA i ⟨n, by omega⟩
  have dia (i : Fin d) : diamond G u⁻¹ (F i) = ∑ j, (D j i : ℂ) • F j := by
    apply eq_of_coeff hbound
    intro n hn
    have hd : coeff G n (diamond G u⁻¹ (F i)) = (jet (dilate e p) (w i) n : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, inv_inv, hu]
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (hn.trans (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos))]
    exact_mod_cast hD i ⟨n, by omega⟩
  refine ⟨htrace ▸ matrix_trace_bound hcop F hli D A act dia, fun hrank => ?_⟩
  have hd : Fintype.card (Fin d) = Module.finrank ℂ (Space G) := by
    rw [hrank, Fintype.card_fin]
  exact (matrix_trace_exact hcop F hli hd D A act dia).trans htrace

#print axioms span_at_prime

end Paper60.OggPort.Scan.Eisen

namespace Paper60.OggPort.Scan.Three
open IndependentWork.GenusEnumeration Kernel
open FullScanSpec FullScanWork FullScanWork.Fac69 SectionSeven
open AlgebraicCurve ModularCurve
open scoped Classical

variable {N m : ℕ} [NeZero N]

theorem modular_at_prime {p : ℕ} [Fact p.Prime] (hv : validB N m = true) (hp : ¬ p ∣ N)
    (hg : 2 ≤ Analytic.genus (gammaDelta N (maskSub _ hv)))
    (hc : 2 * Module.finrank ℂ (cmSubspaceDelta N (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta N (maskSub _ hv)))
    (ht : ((p : ℝ) + 1)^2 < fullTrace (maskSub _ hv) p hp) :
    (∀ u : Analytic.Aut (gammaDelta N (maskSub _ hv)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar N (maskSub _ hv) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar N (maskSub _ hv)), IsFourierModular N (maskSub _ hv) ι a := by
  rw [trace_comparison] at ht
  have hn := neg_one_mem_maskSub hv
  exact ⟨modularityCriterion_analytic _ p hp hn hg (.inl ⟨hc, ht⟩),
    fun ι => modularityCriterion _ p hp ι hn (.inl ⟨hc, ht⟩)⟩

#print axioms modular_at_prime

end Paper60.OggPort.Scan.Three
