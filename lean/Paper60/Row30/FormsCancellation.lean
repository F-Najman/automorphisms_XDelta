import Paper60.Row30.FormsModular
import Paper60.Row30.Coordinates
import TauCeti.NumberTheory.ModularForms.WeakForm
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO

/-! # Cancellation of the constant terms at every cusp of the intermediate group

We use only the order computations for the first three eta quotients. The
constant terms of the five modular forms in any integral cusp chart satisfy
the same homogeneous quadrics as their values in the upper half-plane. With
the first three constant terms zero, the last two equations force the other
two constant terms to vanish. Thus there is no need to identify the different
cusps over a given denominator or to choose square roots of eta multipliers.
-/

namespace Paper60.Row30

open SectionEight.ThirtyCovers Matrix.SpecialLinearGroup TauCeti UpperHalfPlane Filter
open TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane Topology

private theorem scale_quadrics {v : Fin 5 → ℂ} (h : quadrics (change v)) (c : ℂ) :
    quadrics (change (fun i => v i * c)) := by
  have he (i : Fin 5) : change (fun j => v j * c) i = change v i * c := by
    simp only [change, Finset.sum_mul, mul_assoc]
  unfold quadrics
  simp only [he]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination c ^ 2 * h.1
  · linear_combination c ^ 2 * h.2.1
  · linear_combination c ^ 2 * h.2.2

private theorem closed_quadrics :
    IsClosed {v : Fin 5 → ℂ | quadrics (change v)} := by
  simp only [quadrics, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_) <;>
    refine isClosed_eq ?_ continuous_const <;> unfold change <;> fun_prop

/-- The projective line on which the first three eta coordinates are zero
is disjoint from the intersection of the quadrics. -/
theorem eq_zero_of_quadrics_of_first_three {v : Fin 5 → ℂ}
    (h : quadrics (change v)) (h₀ : v 0 = 0) (h₁ : v 1 = 0) (h₂ : v 2 = 0) : v = 0 := by
  obtain ⟨-, hA, hB⟩ := h
  norm_num [change, changeMatrix, Fin.sum_univ_succ, h₀, h₁, h₂] at hA hB
  have ha : v 3 * (v 3 + 4 * v 4) = 0 := by linear_combination hA
  have hb : v 3 ^ 2 + 4 * v 4 ^ 2 = 0 := by linear_combination -hB
  have h₄ : v 4 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rcases mul_eq_zero.mp ha with hr | hr
    · rw [hr] at hb
      linear_combination hb / 4
    · linear_combination (hb - (v 3 - 4 * v 4) * hr) / 20
  have h₃ : v 3 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by simpa [h₄] using hb)
  ext i
  fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄

private theorem first_three_orders :
    ∀ i : Fin 7, i.val < 3 → ∀ d ∈ (30 : ℕ).divisors,
      0 < etaQuotientOrder 30 (etaExponent i) d := by
  decide +kernel

private theorem tendsto_etaForm (s : SL(2, ℤ)) (i : Fin 5) :
    Tendsto (⇑(etaForm i) ∣[(2 : ℤ)] s) atImInfty
      (𝓝 (valueAtInfty (⇑(etaForm i) ∣[(2 : ℤ)] s))) := by
  have hw := ModularFormClass.isWeakForm (Γ := gammaDelta 30 D) (etaForm i)
  exact TauCeti.UpperHalfPlane.tendsto_valueAtInfty
    (by exact_mod_cast (gammaDelta 30 D).strictLevel_pos)
    (periodic_slash_comp_ofComplex hw.slash_eq s)
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := gammaDelta 30 D) (etaForm i) s)

private theorem first_three_constants (s : SL(2, ℤ)) (i : Fin 7) (hi : i.val < 3) :
    valueAtInfty (⇑(etaPiece i) ∣[(2 : ℤ)] s) = 0 := by
  have hz : IsZeroAtImInfty (⇑(etaPiece i) ∣[(2 : ℤ)] s) :=
    (isZeroAtImInfty_etaQuotient_slash_iff 30 _ (eta_weight i) s).mpr
      ((forall_etaQuotientOrder_iff 30 _).mpr (first_three_orders i hi) _)
  exact hz.valueAtInfty_eq_zero

/-- For every integral cusp chart, the two differences vanish as soon as the
pointwise quadrics are known. -/
theorem etaForm_zero_at_cusps_of_quadrics
    (hq : ∀ τ : ℍ, quadrics (change (fun i => etaForm i τ)))
    (s : SL(2, ℤ)) (i : Fin 5) : IsZeroAtImInfty (⇑(etaForm i) ∣[(2 : ℤ)] s) := by
  let v : Fin 5 → ℂ := fun j => valueAtInfty (⇑(etaForm j) ∣[(2 : ℤ)] s)
  have ht : Tendsto (fun τ : ℍ => fun j => (⇑(etaForm j) ∣[(2 : ℤ)] s) τ) atImInfty (𝓝 v) :=
    tendsto_pi_nhds.mpr (tendsto_etaForm s)
  have hlim : quadrics (change v) := by
    refine closed_quadrics.mem_of_tendsto ht (.of_forall fun τ => ?_)
    change quadrics (change (fun j => (⇑(etaForm j) ∣[(2 : ℤ)] s) τ))
    simp only [ModularForm.SL_slash_apply]
    exact scale_quadrics (hq (s • τ)) _
  have hv : v = 0 := eq_zero_of_quadrics_of_first_three hlim
    (first_three_constants s 0 (by decide)) (first_three_constants s 1 (by decide))
    (first_three_constants s 2 (by decide))
  have h := tendsto_pi_nhds.mp ht i
  rw [hv, Pi.zero_apply] at h
  exact h

/-- The order of the first eta quotient in the normalized cusp parameter is
three at denominators 1 and 15 and one elsewhere. -/
theorem etaForm_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 30 s : ℝ) ((etaForm 0 : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (↑(if (30 : ℕ).gcd (s 1 0).natAbs ∈ ({1, 15} : Finset ℕ) then 3 else 1 : ℕ) : ℕ∞) := by
  apply etaQuotient_slash_qExpansion_order 30 (etaExponent 0) (eta_weight 0) s
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 30,
      ((30 / (30 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 30 (etaExponent 0) ((30 : ℕ).gcd a.val) =
      if (30 : ℕ).gcd a.val ∈ ({1, 15} : Finset ℕ) then 3 else 1 := by decide +kernel
  have hg : (30 : ℕ).gcd c = (30 : ℕ).gcd (c % 30) := by
    exact (Nat.gcd_rec 30 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (30 : ℕ).gcd (c ^ 2) = (30 : ℕ).gcd ((c % 30) ^ 2) := by
    rw [Nat.gcd_rec 30 (c ^ 2), Nat.gcd_rec 30 ((c % 30) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((30 / (30 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 30 (etaExponent 0) ((30 : ℕ).gcd c) =
      ((if (30 : ℕ).gcd c ∈ ({1,15} : Finset ℕ) then 3 else 1 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact check ⟨c % 30, Nat.mod_lt _ (by decide)⟩

end Paper60.Row30
