import SectionEightEisenForms

/-! # Hecke norm bounds with a general integral diamond matrix -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup HeckeRing.GL2
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open ModularForm TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N p : ℕ} [NeZero N] [NeZero p] {H : Subgroup (ZMod N)ˣ}

open Eta
open private Paper60.OggPort.Scan.Eta.restrict_eq from SectionEightEta

theorem matrix_trace_bound {ι : Type} [Fintype ι] [DecidableEq ι] (hg : p.Coprime N)
    (forms : ι → Space H) (hli : LinearIndependent ℂ forms)
    (D A : Matrix ι ι ℤ)
    (hA : ∀ i, hecke H p (forms i) = ∑ j : ι, (A j i : ℂ) • forms j)
    (hD : ∀ i, diamond H (ZMod.unitOfCoprime p hg)⁻¹ (forms i) = ∑ j : ι, (D j i : ℂ) • forms j) :
    ((D * A * A).trace : ℝ) ≤
      (LinearMap.trace ℂ (Space H) (sumSqOp (gamma1_le_gammaDelta N H)
        (gammaDelta_le_gamma0 N H) p hg)).re := by
  let h1 := gamma1_le_gammaDelta N H
  let h0 := gammaDelta_le_gamma0 N H
  have : (gammaDelta N H).FiniteIndex := Subgroup.finiteIndex_of_le h1
  have : FiniteDimensional ℂ (Space H) := finiteDimensional_SH
  let T := hecke H p
  let U := diamond H (ZMod.unitOfCoprime p hg)⁻¹ * T
  let B := D * A
  let W := Submodule.span ℂ (Set.range forms)
  have hB (i : ι) : U (forms i) = ∑ j : ι, (B j i : ℂ) • forms j := by
    simp only [U, T, mul_apply_eq_comp, hA, map_sum, map_smul, hD, smul_smul, B,
      Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  obtain ⟨hs, hT⟩ := Paper60.OggPort.Scan.Eta.restrict_eq forms hli T A hA
  obtain ⟨hu, hU⟩ := Paper60.OggPort.Scan.Eta.restrict_eq forms hli U B hB
  have hsq : (U * T).restrict (fun w hw ↦ hu _ (hs w hw)) =
      (U.restrict hu) * (T.restrict hs) := by
    ext x
    rfl
  have htrace := (trace_restrict_le (peterssonCoreH h1) T U
    (peterssonCoreH_adj h1 h0 hg) W hs hu).1
  rw [hsq, hU, hT, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.trace_toLin_eq] at htrace
  let X : Matrix ι ι ℂ := fun i j ↦ (B i j : ℂ)
  let Y : Matrix ι ι ℂ := fun i j ↦ (A i j : ℂ)
  have hcast : (X * Y).trace = (((B * A).trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Y]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re] at htrace
  exact htrace

variable {m s d bound : ℕ}

/-- The basis uses selected coefficients as pivots. The two diamond actions
are checked separately, the first on the terms needed for T₂, the second on
the entire Sturm range. -/
theorem certificate (hv : validB N m = true) (hg : ¬ 2 ∣ N)
    (hb : psiB N * (N.totient / sizeB N m) ≤ 6 * bound)
    (e : Fin s → Pair N) (w : Fin d → Fin s → ℤ)
    (bc : ∀ i, quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _)
    (hi : ∀ i, Invariant (maskSub m hv) e (w i))
    (q : Fin d → ℕ → ℤ)
    (hq : ∀ i (n : Fin (2*bound+1)), jet e (w i) n = q i n)
    (degrees : Fin d → ℕ) (hdeg : ∀ i, degrees i ≤ 2*bound)
    (c : ℤ) (hc : c ≠ 0)
    (W : Matrix (Fin d) (Fin d) ℤ)
    (hpiv : ∀ i j, ∑ k, W i k * q j (degrees k) = if i = j then c else 0)
    (v : ZMod N) (hv2 : 2*v = 1)
    (A D : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i (n : Fin (bound+1)),
        q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e v) (w i) (n.val / 2) else 0) =
          ∑ j, A j i * q j n)
    (hD : ∀ i (n : Fin (bound+1)),
        jet (dilate e 2) (w i) n = ∑ j, D j i * q j n)
    (t : ℤ) (ht : (D * A * A).trace = t) :
    (t : ℝ) ≤ fullTrace (maskSub m hv) 2 hg := by
  let G := maskSub m hv
  let F (i : Fin d) : Space G := Eisen.form (bc i) (hi i)
  have he (i : Fin d) (n : ℕ) (hn : n ≤ 2*bound) : coeff G n (F i) = (q i n : ℂ) := by
    exact (Eisen.coeff_form (bc i) (hi i) n).trans (congrArg Int.cast (hq i ⟨n, by omega⟩))
  have hli : LinearIndependent ℂ F :=
    independent_of_coeff F degrees (fun i j => q i (degrees j)) (fun i j => he i _ (hdeg j)) W hc hpiv
  have hbound : (gammaDelta N G).index ≤ 6 * bound := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    exact hb
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr hg
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod N) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod N) = v := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu, hv2]
  rw [← ht, trace_comparison]
  apply matrix_trace_bound hcop F hli D A
  · intro i
    apply eq_of_coeff hbound
    intro n hn
    rw [coeff_hecke Nat.prime_two hcop, he i _ (by omega)]
    have hd : coeff G (n / 2) (diamond G u (F i)) =
        (jet (dilate e v) (w i) (n / 2) : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, hv']
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    have h := hA i ⟨n, by omega⟩
    exact_mod_cast h
  · intro i
    apply eq_of_coeff hbound
    intro n hn
    have hd : coeff G n (diamond G u⁻¹ (F i)) = (jet (dilate e 2) (w i) n : ℂ) := by
      dsimp only [F]
      rw [coeff_diamond, inv_inv, hu]
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul, he _ n (by omega)]
    exact_mod_cast hD i ⟨n, by omega⟩

#print axioms matrix_trace_bound
#print axioms certificate

end
end Paper60.OggPort.Scan.Eisen
