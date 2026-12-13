import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic

/-! # Distinct orders of functions with bounded poles

On a genus-four curve, Riemann–Roch gives `dim L(7R) = 4`. For each order
attained at `P`, requiring strictly higher order cuts down the dimension.
-/

namespace Paper60.Yang37

open TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open TauCeti.RiemannSurface MeromorphicFunction divisorSections
open scoped Manifold

set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X]

private theorem order_count_le (P : X) (D : WeilDivisor X)
    [FiniteDimensional ℂ (toMeromorphic D).range]
    {n : ℕ} (F : Fin n → WeilDivisor X)
    (hpr : ∀ i, (orderSystem X).divisorClass (F i) = 0)
    (heff : ∀ i, 0 ≤ F i + D)
    (hinj : Function.Injective fun i => WeilDivisor.coeff (F i) P) :
    n ≤ Module.finrank ℂ (toMeromorphic D).range := by
  let w (i : Fin n) := (F i).coeff P
  -- Replace the order bound at P by m, leaving the other bounds unchanged.
  let B (m : ℤ) := D - (D.coeff P + m) • ofPoint P
  let V (m : ℤ) := (toMeromorphic (B m)).range
  have hP (m : ℤ) : (B m).coeff P = -m := by
    dsimp only [B]
    rw [coeff_sub, coeff_zsmul, coeff_ofPoint_self, mul_one]
    omega
  have hoff (m : ℤ) {x : X} (hx : x ≠ P) : (B m).coeff x = D.coeff x := by
    simp [B, coeff_ofPoint_of_ne hx]
  have hanti : Antitone V := by
    intro a b hab
    apply range_toMeromorphic_mono
    refine WeilDivisor.le_iff.mpr fun x ↦ ?_
    by_cases hx : x = P
    · rw [hx, hP, hP]
      exact neg_le_neg hab
    · rw [hoff _ hx, hoff _ hx]
  have hbase : V (-D.coeff P) = (toMeromorphic D).range := by
    have h : B (-D.coeff P) = D := by simp [B]
    exact congrArg (fun E : WeilDivisor X ↦ (toMeromorphic E).range) h
  have hmin (i : Fin n) (x : X) : -D.coeff x ≤ (F i).coeff x := by
    have h := WeilDivisor.le_iff.mp (heff i) x
    rw [coeff_zero, coeff_add] at h
    exact neg_le_iff_add_nonneg.mpr h
  have hdrop (i : Fin n) (m : ℤ) (hm : -D.coeff P ≤ m) (hi : m ≤ w i) :
      Module.finrank ℂ (V (w i + 1)) < Module.finrank ℂ (V m) := by
    have hle : V m ≤ (toMeromorphic D).range := (hanti hm).trans_eq hbase
    have := Submodule.finiteDimensional_of_le hle
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (hanti (by omega)) ?_
    obtain ⟨u, hu⟩ := (orderSystem X).divisorClass_eq_zero_iff.mp (hpr i)
    change (orderSystem X).principalDivisor u = F i at hu
    have hmem (k : ℤ) : (u.toMul : MeromorphicFunction X) ∈ V k ↔ k ≤ w i := by
      dsimp only [V]
      rw [mem_range_toMeromorphic_iff]
      simp only [← coe_coeff_principalDivisor_orderSystem, hu, WithTop.coe_le_coe]
      change (∀ x, -(B k).coeff x ≤ (F i).coeff x) ↔ _
      refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
      · simpa only [hP, neg_neg] using h P
      by_cases hx : x = P
      · rw [hx, hP, neg_neg]
        exact h
      · rw [hoff _ hx]
        exact hmin i x
    intro h
    have := (hmem _).mp (h ((hmem m).mpr hi))
    omega
  -- Each attained order determines a distinct dimension after the drop.
  let r (i : Fin n) : Fin (Module.finrank ℂ (toMeromorphic D).range) :=
    ⟨Module.finrank ℂ (V (w i + 1)), by
      rw [← hbase]
      exact hdrop i _ le_rfl (hmin i P)⟩
  have hlt (i j : Fin n) (h : w i < w j) : r j < r i :=
    hdrop j _ ((hmin i P).trans (show w i ≤ w i + 1 by omega)) (by omega)
  have hr : Function.Injective r := by
    intro i j hij
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · exact (hlt i j h).ne hij.symm |>.elim
    · exact hinj h
    · exact (hlt j i h).ne hij |>.elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r hr

variable [T2Space X]

/-- Five principal divisors bounded below by `-7R` cannot have pairwise
distinct coefficients at a point of a compact genus-four curve. -/
theorem five_orders_impossible (hg : analyticGenus X = 4) (P R : X)
    (F : Fin 5 → WeilDivisor X)
    (hpr : ∀ i, (orderSystem X).divisorClass (F i) = 0)
    (heff : ∀ i, 0 ≤ F i + (7 : ℕ) • WeilDivisor.ofPoint R)
    (hinj : Function.Injective fun i => WeilDivisor.coeff (F i) P) : False := by
  let D := (7 : ℕ) • ofPoint R
  have hd : WeilDivisor.degree D = 7 := by simp [D]
  have hvan : Subsingleton (divisorCechCohomology D 1) :=
    subsingleton_divisorCechCohomology_one_of_degree_gt (by rw [hd, hg]; norm_num)
  have hrr := finrank_divisorSheaf_euler_characteristic D
  have hz : Module.finrank ℂ (divisorCechCohomology D 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hz, Nat.cast_zero, sub_zero, hd, hg] at hrr
  change (Module.finrank ℂ (divisorSections D ⊤) : ℤ) = _ at hrr
  have hdim : Module.finrank ℂ (toMeromorphic D).range = 4 := by
    rw [LinearMap.finrank_range_of_inj (toMeromorphic_injective D)]
    omega
  have : Module.Finite ℂ (toMeromorphic D).range := Module.finite_of_finrank_pos (by omega)
  have h := order_count_le P D F hpr heff hinj
  omega

end Paper60.Yang37
