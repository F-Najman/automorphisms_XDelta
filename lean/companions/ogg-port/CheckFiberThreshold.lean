import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
import TauCeti.RingTheory.Polynomial.Vieta

/-! # Testing the multiplicity of a moving root

The coefficients of a monic polynomial vary holomorphically when the
elementary symmetric functions of its roots do. If a holomorphic root occurs
at least m times throughout a neighbourhood, erase those m copies. The
evaluation of the remaining polynomial detects an increase in multiplicity.
This works at collisions of the other roots, without choosing local branches.
-/

set_option autoImplicit false
namespace Paper60.OggPort
open Filter
open scoped Topology
noncomputable section

private theorem analyticAt_esymm_erase {R : ℂ → Multiset ℂ} {v : ℂ → ℂ} {z : ℂ}
    (hv : AnalyticAt ℂ v z) (he : ∀ j, AnalyticAt ℂ (fun t => (R t).esymm j) z)
    (hm : ∀ᶠ t in 𝓝 z, v t ∈ R t) (j : ℕ) :
    AnalyticAt ℂ (fun t => ((R t).erase (v t)).esymm j) z := by
  induction j with
  | zero => simp only [Multiset.esymm_zero]; exact analyticAt_const
  | succ j ih =>
    refine ((he (j+1)).sub (hv.mul ih)).congr ?_
    filter_upwards [hm] with t ht
    have e := Multiset.esymm_cons (v t) ((R t).erase (v t)) j
    rw [Multiset.cons_erase ht] at e
    exact sub_eq_of_eq_add e

/-- A local equation for a jump above a known lower bound on root multiplicity. -/
theorem analyticAt_count_threshold {z : ℂ} {v : ℂ → ℂ} (hv : AnalyticAt ℂ v z)
    (m : ℕ) {d : ℕ} {R : ℂ → Multiset ℂ}
    (hd : ∀ᶠ t in 𝓝 z, (R t).card = d)
    (he : ∀ j, AnalyticAt ℂ (fun t => (R t).esymm j) z)
    (hm : ∀ᶠ t in 𝓝 z, m ≤ (R t).count (v t)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ ∀ᶠ t in 𝓝 z, F t = 0 ↔ m < (R t).count (v t) := by
  induction m generalizing d R with
  | zero =>
    refine ⟨fun t => ((R t).map fun w => v t - w).prod, ?_, ?_⟩
    · have h := (hv.pow d).add (Finset.analyticAt_fun_sum (Finset.Icc 1 d) fun j _ =>
        ((analyticAt_const (v := (-1 : ℂ) ^ j)).mul (he j)).mul (hv.pow (d-j)))
      refine h.congr ?_
      filter_upwards [hd] with t ht
      exact (Multiset.prod_map_sub_eq_pow_add_sum_esymm ht (v t)).symm
    · exact .of_forall fun _ => Multiset.prod_map_sub_eq_zero_iff.trans Multiset.count_pos.symm
  | succ m ih =>
    have hvR : ∀ᶠ t in 𝓝 z, v t ∈ R t :=
      hm.mono fun t ht => Multiset.count_pos.mp (by omega)
    have hcard : ∀ᶠ t in 𝓝 z, ((R t).erase (v t)).card = d.pred := by
      filter_upwards [hd, hvR] with t ht ht'
      rw [Multiset.card_erase_of_mem ht', ht]
    obtain ⟨F, hF, hf⟩ := ih (R := fun t => (R t).erase (v t)) hcard
      (analyticAt_esymm_erase hv he hvR) (by
        filter_upwards [hm] with t ht
        rw [Multiset.count_erase_self]
        omega)
    refine ⟨F, hF, ?_⟩
    filter_upwards [hf] with t ht
    rw [ht, Multiset.count_erase_self]
    omega

#print axioms analyticAt_count_threshold
end
end Paper60.OggPort
