import Paper60.Exceptional108Work.Field108
import Paper60.Level63LiftComparison
import Paper60.CompactCurve

/-!
# Harrison's involution is a non-modular automorphism of the actual `X₀(108)`

`σ` preserves all homogeneous relations of `rc` (`sigma_relations`) and `rc` generates the
function field (`projectiveField_eq_top`), so `σ` induces a field automorphism `e` and hence a
biholomorphism `u` of the compact curve with `f (u x) = e f x`.

Non-modularity.  If `u` were modular, `y = u(∞)` would be a cusp `s∞`.  But
`rc i / rc 5 (y) = e(rc i / rc 5)(∞) = const · (rc (perm i) / rc 7)(∞)` is finite, because
`rc 7` has a simple pole at `∞` and every ratio has at most a simple pole at cusps.  Since
`rc 5 = 2`, all `rc i` are finite at `y`; hence so are the ratios of `η₁ = (x₄ - x₈)/8`,
`η₄ = (x₆ + x₉)/2` and `η₂ = (2x₇ - x₆ - x₉)/18`.  At every cusp one of these has a simple pole
(an exact eta-order computation over all residues mod `108`): contradiction.
-/

namespace Paper60.Exceptional108

open TauCeti TauCeti.RiemannSurface MeromorphicFunction UpperHalfPlane MvPolynomial
open Subgroup.CompactifiedQuotient CongruenceSubgroup TauCeti.ModularForm
open scoped MatrixGroups Matrix OnePoint Manifold

noncomputable section

/-! ### Finite values -/

def FiniteAt (y : X108) (f : K108) : Prop := ∃ a : ℂ, f y = (a : OnePoint ℂ)

theorem finiteAt_add {y : X108} {f g : K108} (hf : FiniteAt y f) (hg : FiniteAt y g) :
    FiniteAt y (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, MeromorphicFunction.add_apply_of_eq_coe ha hb⟩

theorem finiteAt_mul {y : X108} {f g : K108} (hf : FiniteAt y f) (hg : FiniteAt y g) :
    FiniteAt y (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a * b, MeromorphicFunction.mul_apply_of_eq_coe ha hb⟩

theorem finiteAt_const (y : X108) (a : ℂ) : FiniteAt y (algebraMap ℂ K108 a) :=
  ⟨a, congrFun (MeromorphicFunction.coe_algebraMap a) y⟩

theorem finiteAt_smul {y : X108} {f : K108} (a : ℂ) (hf : FiniteAt y f) : FiniteAt y (a • f) := by
  rw [Algebra.smul_def]
  exact finiteAt_mul (finiteAt_const y a) hf

theorem finiteAt_sub {y : X108} {f g : K108} (hf : FiniteAt y f) (hg : FiniteAt y g) :
    FiniteAt y (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact finiteAt_add hf (finiteAt_smul _ hg)

theorem finiteAt_of_order {y : X108} {f : K108} (h : 0 ≤ order y f) : FiniteAt y f := by
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp (order_nonneg_iff.mp h)
  exact ⟨a, ha.symm⟩

theorem not_finiteAt_of_order {y : X108} {f : K108} (h : order y f < 0) : ¬ FiniteAt y f := by
  rintro ⟨a, ha⟩
  rw [order_neg_iff.mp h] at ha
  exact OnePoint.infty_ne_coe a ha

/-! ### Behaviour at `∞` -/

theorem rc_seven : rc 7 = ec 0 := by
  rw [ec_eq]
  simp [echelonCoef, Fin.sum_univ_succ]

theorem ord_rc_ge (p : Fin 10) (hp : rc p ≠ 0) : -1 ≤ infinityPlace.ord (rc p) := by
  have hc : ((infinityPlace.ord (rc p) : ℤ) : WithTop ℤ) = order infinityPoint (rc p) :=
    coe_ord_place infinityPoint hp
  have h := ratio_order_cusp_ge (coordinate p) 1
  change ((-1 : ℤ) : WithTop ℤ) ≤ order infinityPoint (rc p) at h
  rw [← hc] at h
  exact_mod_cast h

theorem finite_div_rc7 (p : Fin 10) : FiniteAt infinityPoint (rc p / rc 7) := by
  by_cases hp : rc p = 0
  · rw [hp, zero_div]
    exact ⟨0, congrFun MeromorphicFunction.coe_zero _⟩
  have h7 : rc 7 ≠ 0 := by
    rw [rc_seven]
    exact ec_ne_zero 0
  have hq : rc p / rc 7 ≠ 0 := div_ne_zero hp h7
  apply finiteAt_of_order
  have hc : ((infinityPlace.ord (rc p / rc 7) : ℤ) : WithTop ℤ) =
      order infinityPoint (rc p / rc 7) := coe_ord_place infinityPoint hq
  rw [← hc]
  have hm := infinityPlace.ord_mul hq h7
  rw [div_mul_cancel₀ _ h7] at hm
  have h1 : infinityPlace.ord (rc 7) = -1 := by
    rw [rc_seven, ec_ord]
    rfl
  have h2 := ord_rc_ge p hp
  exact_mod_cast (show (0 : ℤ) ≤ infinityPlace.ord (rc p / rc 7) by omega)

/-! ### The eta quotients in Harrison's coordinates -/

theorem etaForm_one : etaForm 1 = (1 / 8 : ℂ) • (coordinate 4 - coordinate 8) := by
  ext τ
  simp [coordinate, Fin.sum_univ_succ, coordNumerator]
  ring

theorem etaForm_four : etaForm 4 = (1 / 2 : ℂ) • (coordinate 6 + coordinate 9) := by
  ext τ
  simp [coordinate, Fin.sum_univ_succ, coordNumerator]
  ring

theorem etaForm_two :
    etaForm 2 = (1 / 18 : ℂ) • ((2 : ℂ) • coordinate 7 - coordinate 6 - coordinate 9) := by
  ext τ
  simp [coordinate, Fin.sum_univ_succ, coordNumerator]
  ring

theorem eta_finite {y : X108} (h : ∀ i, FiniteAt y (rc i)) (j : Fin 10)
    (hj : j = 1 ∨ j = 2 ∨ j = 4) : FiniteAt y (ratio (etaForm j)) := by
  rcases hj with rfl | rfl | rfl
  · rw [← ratioLinear_apply, etaForm_one, map_smul, map_sub]
    exact finiteAt_smul _ (finiteAt_sub (h 4) (h 8))
  · rw [← ratioLinear_apply, etaForm_two, map_smul, map_sub, map_sub, map_smul]
    exact finiteAt_smul _ (finiteAt_sub (finiteAt_sub (finiteAt_smul _ (h 7)) (h 6)) (h 9))
  · rw [← ratioLinear_apply, etaForm_four, map_smul, map_add]
    exact finiteAt_smul _ (finiteAt_add (h 6) (h 9))

/-- Which eta quotient has a simple pole at the cusps with denominator `g`. -/
def pick (g : ℕ) : Fin 10 := if g = 27 ∨ g = 54 then 1 else if g = 108 then 4 else 2

theorem pick_cases (g : ℕ) : pick g = 1 ∨ pick g = 2 ∨ pick g = 4 := by
  unfold pick
  split_ifs <;> simp

theorem eta_pick_order (s : SL(2, ℤ)) :
    (cuspWidthGamma0 108 s : ℚ) *
      etaQuotientOrder 108 (etaExp (pick ((108 : ℕ).gcd (s 1 0).natAbs))) (s 1 0) = 1 := by
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 108,
      ((108 / (108 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        etaQuotientOrder 108 (etaExp (pick ((108 : ℕ).gcd a.val))) ((108 : ℕ).gcd a.val) = 1 := by
    decide +kernel
  have hg : (108 : ℕ).gcd c = (108 : ℕ).gcd (c % 108) :=
    (Nat.gcd_rec 108 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (108 : ℕ).gcd (c ^ 2) = (108 : ℕ).gcd ((c % 108) ^ 2) := by
    rw [Nat.gcd_rec 108 (c ^ 2), Nat.gcd_rec 108 ((c % 108) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← etaQuotientOrder_gcd]
  change ((108 / (108 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    etaQuotientOrder 108 (etaExp (pick ((108 : ℕ).gcd c))) ((108 : ℕ).gcd c) = 1
  rw [hg₂, hg]
  exact check ⟨c % 108, Nat.mod_lt _ (by decide)⟩

/-! ### The automorphism -/

section Automorphism

variable {z c : ℂ} (e : K108 ≃ₐ[ℂ] K108)
  (he : ∀ p : MvPolynomial (Fin 10) ℂ, e (aeval (projectiveRatios rc 5) p) =
    aeval (projectiveRatios (projectiveMatrixRow rc (sigmaMatrix z c)) 5) p)
include he

theorem e_ratio (i : Fin 10) :
    e (rc i / rc 5) = algebraMap ℂ K108 (sigmaCoef z c i / sigmaCoef z c 5) *
      (rc (sigmaPerm i) / rc 7) := by
  have h := he (X i)
  simp only [aeval_X, projectiveRatios] at h
  rw [h, projectiveMatrixRow, vecMul_sigmaMatrix, vecMul_sigmaMatrix, map_div₀,
    mul_div_mul_comm]
  rfl

theorem rc_finite_at_image (i : Fin 10) :
    FiniteAt (MeromorphicComparison.points e infinityPoint) (rc i) := by
  have hq : FiniteAt (MeromorphicComparison.points e infinityPoint) (rc i / rc 5) := by
    obtain ⟨a, ha⟩ := finiteAt_mul (finiteAt_const infinityPoint (sigmaCoef z c i / sigmaCoef z c 5))
      (finite_div_rc7 (sigmaPerm i))
    refine ⟨a, ?_⟩
    rw [MeromorphicComparison.apply_points, e_ratio e he i]
    exact ha
  have hr : rc i = algebraMap ℂ K108 2 * (rc i / rc 5) := by
    rw [map_ofNat, ← rc_five, mul_div_cancel₀ _ rc_ne_zero_five]
  rw [hr]
  exact finiteAt_mul (finiteAt_const _ 2) hq

end Automorphism

/-- **Harrison's Theorem 4.4 on the actual curve**: `X₀(108)` has a non-modular automorphism. -/
theorem exists_nonmodular : ∃ u : Analytic.Aut (gammaDelta 108 ⊤), ¬ Analytic.IsModular u := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 3 = 2 := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by norm_num)
  obtain ⟨e, he⟩ := exists_projectiveMatrixAutomorphism_of_homogeneous_relations rc
    (sigmaGL hz hc) rc_ne_zero_five projectiveField_eq_top
    (fun p n hp ↦ sigma_relations hz hc p n hp)
  refine ⟨MeromorphicComparison.biholomorph e, fun hu ↦ ?_⟩
  obtain ⟨C, hC⟩ := Analytic.modular_preserves_cusps hu ((gammaDelta 108 ⊤).cuspOrbitOfSL2Z 1)
  obtain ⟨s, rfl⟩ := (gammaDelta 108 ⊤).cuspOrbitOfSL2Z_surjective C
  have hy : MeromorphicComparison.points e infinityPoint =
      ofCusp ((gammaDelta 108 ⊤).cuspOrbitOfSL2Z s) := hC
  have hfin (i : Fin 10) : FiniteAt (ofCusp ((gammaDelta 108 ⊤).cuspOrbitOfSL2Z s)) (rc i) := by
    rw [← hy]
    exact rc_finite_at_image e he i
  have hord := ratio_eta_order_cusp (pick ((108 : ℕ).gcd (s 1 0).natAbs)) s (eta_pick_order s)
  apply not_finiteAt_of_order (by rw [hord]; exact WithTop.coe_lt_coe.mpr (by norm_num))
    (eta_finite hfin _ (pick_cases _))

#print axioms exists_nonmodular

end
end Paper60.Exceptional108
