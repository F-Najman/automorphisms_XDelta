import Paper60.Yang37FibreMarked
import Paper60.Yang37Inertia
import Paper60.Yang37FibreFricke

/-! # The common analytic order of the two differences in Remark 9.3

A diamond interchanges the two differences up to sign. Fricke and the
injectivity furnished by the elliptic stabilizers then reduce both order
questions to the same divisor above infinity on the compact analytic X₁(37).
-/

noncomputable section
namespace Paper60.Yang37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open TauCeti.AlgebraicGeometry WeilDivisor
open Analytic ClaudeWork.DescentModular Descent
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane OnePoint

attribute [local instance] compact

private def autMap (u : Analytic.Aut (gammaDelta 37 delta37)) :
    FiniteHolomorphicMap (X delta37) (X delta37) :=
  .ofMDifferentiable (u.mdifferentiable (by simp)) (by
    have := ChartedSpace.perfectSpace (H := ℂ) (X := X delta37)
    obtain ⟨x, y, h⟩ := (PerfectSpace.nontrivial (X delta37)).exists_pair_ne
    exact ⟨x, y, u.injective.ne h⟩)

private theorem order_dvd (u : Analytic.Aut (gammaDelta 37 delta37))
    (p q : X delta37) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (ofPoint p - ofPoint q)) ∣
      addOrderOf ((orderSystem (X delta37)).divisorClass (ofPoint (u p) - ofPoint (u q))) := by
  let F := autMap u
  have he (x : X delta37) : divisorPullback F (ofPoint (u x)) = ofPoint x := by
    apply WeilDivisor.ext
    intro y
    rw [coeff_divisorPullback, show localMultiplicity F y = 1 from aut_localMultiplicity u y,
      Nat.cast_one, one_mul]
    change coeff _ (u y) = _
    by_cases h : y = x
    · subst y; simp
    rw [coeff_ofPoint_of_ne (show u y ≠ u x from u.injective.ne h), coeff_ofPoint_of_ne h]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  have h := addOrderOf_nsmul_eq_zero ((orderSystem (X delta37)).divisorClass (ofPoint (u p) - ofPoint (u q)))
  rw [← map_nsmul] at h ⊢
  obtain ⟨v, hv⟩ := (orderSystem (X delta37)).divisorClass_eq_zero_iff.mp h
  have hp := principalDivisor_comap F v.toMul
  change (orderSystem (X delta37)).principalDivisor v = _ at hv
  rw [show Additive.ofMul v.toMul = v from rfl, hv, map_nsmul, map_sub (divisorPullback F), he, he] at hp
  exact (orderSystem (X delta37)).divisorClass_eq_zero_iff.mpr ⟨_, hp⟩

/-- An automorphism preserves the order of the difference of two points. -/
theorem point_difference_order (u : Analytic.Aut (gammaDelta 37 delta37))
    (p q : X delta37) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (ofPoint p - ofPoint q)) =
      addOrderOf ((orderSystem (X delta37)).divisorClass (ofPoint (u p) - ofPoint (u q))) := by
  apply Nat.dvd_antisymm (order_dvd u p q)
  simpa using order_dvd u.symm (u p) (u q)

private def M : SL(2, ℤ) := ⟨!![19,1;37,2], by norm_num [Matrix.det_fin_two]⟩

private theorem M_mem : M ∈ CongruenceSubgroup.Gamma0 37 :=
  CongruenceSubgroup.Gamma0_mem.mpr (by decide)

private def diamondTwo : Analytic.Aut (gammaDelta 37 delta37) :=
  normalizerAut ⟨sl2zToPSL2R M, Level37.map_le_normalizer 37 delta37
    (Subgroup.mem_map_of_mem _ M_mem)⟩

private def T (n : ℤ) : SL(2, ℤ) := ⟨!![1,n;0,1], by simp [Matrix.det_fin_two]⟩

private def transitionTwo (i j : I) (n : ℤ) :=
  M * cuspMatrix .zero i * T n * (cuspMatrix .zero j)⁻¹

private theorem diamondTwo_apply (i j : I) (n : ℤ)
    (hc : ((transitionTwo i j n) 1 0 : ZMod 37) = 0)
    (hd : ((transitionTwo i j n) 1 1 : ZMod 37) = 1) :
    diamondTwo (downstairs .zero i) = downstairs .zero j := by
  have hh : transitionTwo i j n ∈ gammaDelta 37 delta37 :=
    mem_gammaDelta_entries_iff.mpr ⟨hc, 1, delta37.one_mem, hd.symm⟩
  let h := Subgroup.conjAct_pointwise_smul_eq_self
    (Level37.map_le_normalizer 37 delta37 (Subgroup.mem_map_of_mem sl2zToPSL2R M_mem))
  change Subgroup.compactifiedQuotientConj h (marked delta37 .zero i) = marked delta37 .zero j
  rw [marked, marked, Subgroup.compactifiedQuotientConj_ofCusp]
  apply congrArg ofCusp
  trans (gammaDelta 37 delta37).cuspOrbitOfSL2Z (M * cuspMatrix .zero i)
  · unfold Subgroup.cuspOrbitOfSL2Z
    rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
    congr 2
    change sl2zToPSL2R M • (sl2zToPSL2R _ • (∞ : OnePoint ℝ)) = sl2zToPSL2R _ • ∞
    rw [map_mul, mul_smul]
  · refine (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr ⟨_, hh, ?_⟩
    rw [show (M * cuspMatrix .zero i)⁻¹ * transitionTwo i j n * cuspMatrix .zero j = T n by
      unfold transitionTwo; group]
    rfl

/-- The order of the two marked differences is the same before any comparison
with modular-unit coordinates. -/
theorem common_order (b : Bool) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (markedDifference .zero b)) =
      addOrderOf ((orderSystem (X delta37)).divisorClass (markedDifference .zero false)) := by
  cases b
  · rfl
  have h := point_difference_order diamondTwo (downstairs .zero 3) (downstairs .zero 0)
  rw [diamondTwo_apply 3 7 14 (by decide) (by decide),
    downstairs_eq_of_orbit .zero 7 0 (by decide),
    diamondTwo_apply 0 1 19 (by decide) (by decide),
    ← neg_sub (ofPoint (downstairs .zero 1)) (ofPoint (downstairs .zero 0)),
    map_neg, addOrderOf_neg] at h
  exact h

/-- The single divisor on the Fourier side used in the comparison. -/
def fourierDifference : WeilDivisor (X (NormalizerLean.pmOne 37)) :=
  divisorPullback (forget pmOne_le_delta37) (markedDifference .infinity false)

theorem reduction_to_fourier (b : Bool) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (markedDifference .zero b)) =
      addOrderOf ((orderSystem (X (NormalizerLean.pmOne 37))).divisorClass fourierDifference) := by
  rw [common_order]
  have h := point_difference_order (frickeAut delta37)
    (marked delta37 .zero 1) (marked delta37 .zero 0)
  rw [fricke_marked_zero, fricke_marked_zero] at h
  refine h.trans (cuspidal_order (markedDifference .infinity false) ?_)
  intro z
  rw [markedDifference, coeff_sub, coeff_ofPoint_of_ne, coeff_ofPoint_of_ne, sub_zero]
  all_goals intro he; cases he

/-- A restricted comparison with the Yang presentation. Only the multiples
3, 7 and 21 of one degree-zero divisor above infinity are involved. -/
def PrincipalComparison : Prop :=
  ∀ n : ℕ, n ∈ ([3, 7, 21] : List ℕ) →
    ((orderSystem (X (NormalizerLean.pmOne 37))).divisorClass (n • fourierDifference) = 0 ↔
      rowCoordinates .infinity (n • fourierDifference) ∈ principal)

/-- The three comparisons suffice for exact order on both zero-cusp differences. -/
theorem order_of_principal_comparison (h : PrincipalComparison) (b : Bool) :
    addOrderOf ((orderSystem (X delta37)).divisorClass (markedDifference .zero b)) = 21 := by
  rw [reduction_to_fourier]
  have hc (n : ℕ) (hn : n ∈ ([3, 7, 21] : List ℕ)) :
      n • (orderSystem (X (NormalizerLean.pmOne 37))).divisorClass fourierDifference = 0 ↔
        n • difference false ∈ principal := by
    rw [← map_nsmul, h n hn, map_nsmul, show rowCoordinates .infinity fourierDifference =
      difference false from pullback_coordinates .infinity false]
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul ((hc 21 (by decide)).mpr (upper false))
  intro p hp hd
  have hdiv : 21 / p = 3 ∨ 21 / p = 7 := by
    have := Nat.le_of_dvd (by decide : 0 < 21) hd
    interval_cases p <;> first | decide | revert hp hd; decide
  intro he
  have hbad := lower false _ ((hc (21 / p) (by rcases hdiv with h|h <;> rw [h] <;> decide)).mp he)
  omega

/-- For every point over zero other than the standard zero cusp, this single
comparison implies the order claimed in Remark 9.3 on the analytic curve. -/
theorem remark93_of_principal_comparison (h : PrincipalComparison)
    (x : X delta37) (hx : Level37.forgetful x = baseCusp ⊤ .zero)
    (hne : x ≠ baseCusp delta37 .zero) :
    addOrderOf ((orderSystem (X delta37)).divisorClass
      (ofPoint x - ofPoint (baseCusp delta37 .zero))) = 21 := by
  obtain ⟨b, hb⟩ := downstairs_difference .zero x hx hne
  rw [hb]
  exact order_of_principal_comparison h b

end Paper60.Yang37
