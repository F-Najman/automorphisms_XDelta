import Paper60.SectionEight.X1Descent
import Paper60.AutomorphismLiftingWork.L36Six
import NormalizerLean.AtkinLehner

/-! # Two Atkin–Lehner elements on the compact analytic curve X₁(21)

The elliptic matrix at 3 gives an order-six stabilizer element. The matrix at 7
squares to the nontrivial deck transformation for the double cover of X_{±1,±8}(21).
-/

namespace Paper60.SectionEight.CentralMatrices

open Matrix Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries Paper60.ClaudeWork.DescentModular
open Paper60.ClaudeWork.CorollaryX1 Paper60.SectionEight.X1Covers Paper60.X21HyperellipticWork
open NormalizerLean (pmOne)
open scoped MatrixGroups UpperHalfPlane Manifold

noncomputable section

abbrev X := Curve (X1Group 21)
private abbrev Norm := Subgroup.normalizer (projectiveGroup (X1Group 21) : Set PSL(2, ℝ))

private def atkin {Q : ℕ} (hQ : Q ∣ 21) {M : SL(2, ℝ)}
    (hM : NormalizerLean.IsAtkinLehner 21 Q M) : Norm :=
  ⟨projSL M, proj_mem_normalizer 21 _ _ (by
    rw [gammaDeltaReal_eq_normalizerLean]
    exact NormalizerLean.isAtkinLehner_mem_normG_pmGamma1R' hQ hM)⟩

private theorem pow_eq_one_iff {Q : ℕ} (hQ : Q ∣ 21) {M : SL(2, ℝ)}
    (hM : NormalizerLean.IsAtkinLehner 21 Q M) (k : ℕ) :
    normalizerAut (atkin hQ hM) ^ k = 1 ↔ M ^ k ∈ gammaDeltaReal 21 (pmOne 21) := by
  rw [← L36.normalizerAut_pow, ← L36.normalizerAut_one, normalizerAut_eq_iff,
    QuotientGroup.mk_one, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    ← comap_map_gammaDeltaReal 21 (pmOne 21) (Subgroup.mem_zpowers _), map_gammaDeltaReal,
    Subgroup.mem_comap, Subgroup.coe_pow, map_pow]
  rfl

private theorem nontrivial_of_entry {M : SL(2, ℝ)} {a b c d : ℤ}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hd : (d : ZMod 21) ≠ 1) (hd' : (d : ZMod 21) ≠ -1) :
    M ∉ gammaDeltaReal 21 (pmOne 21) := by
  rw [gammaDeltaReal_eq_normalizerLean]
  intro hm
  obtain ⟨u, hu, he⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR hM hm
  rcases NormalizerLean.mem_pmOne.mp hu with rfl | rfl
  · exact hd he.symm
  · exact hd' he.symm

private def M3 : SL(2, ℝ) :=
  ⟨(Real.sqrt 3)⁻¹ • !![3, -1; 21, -6], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private theorem m3 : NormalizerLean.IsAtkinLehner 21 3 M3 :=
  ⟨1, -1, 1, -2, by decide, by norm_num [M3]⟩

private theorem m3_sq : ((M3 ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![-4, 1; -21, 5] := by
  rw [sq, coe_mul]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
    (by norm_num) (X := !![-4, 1; -21, 5]) (W := !![3, -1; 21, -6]) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem m3_cube : ((M3 ^ 3 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt 3)⁻¹ • !![9, -2; 42, -9] := by
  rw [pow_succ, coe_mul, m3_sq, show (M3 : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt 3)⁻¹ • !![3, -1; 21, -6] from rfl, Matrix.mul_smul, mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem m3_six : M3 ^ 6 = -1 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]
  apply Subtype.ext
  rw [coe_mul, m3_cube,
    NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
      (by norm_num) (X := !![-1, 0; 0, -1]) (by
        rw [mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem cube_not_mem : M3 ^ 3 ∉ gammaDeltaReal 21 (pmOne 21) := by
  intro h
  have he : ∃ n : ℤ, ((M3 ^ 3 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = n := by
    obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp h
    rw [← hg]
    exact ⟨g 0 1, by simp⟩
  rw [m3_cube] at he
  obtain ⟨n, hn⟩ := he
  norm_num at hn
  have hsq : ((3 * n ^ 2 : ℤ) : ℝ) = 4 := by
    push_cast
    rw [← hn]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have : 3 * n ^ 2 = 4 := by exact_mod_cast hsq
  omega

/-- An elliptic Atkin–Lehner element of order six, with its fixed point. -/
theorem exists_order_six_fixed : ∃ u : X1Aut 21, orderOf u = 6 ∧ ∃ x : X, u x = x := by
  let w := atkin (by decide : 3 ∣ 21) m3
  have hp := pow_eq_one_iff (by decide : 3 ∣ 21) m3
  refine ⟨normalizerAut w, ?_, ?_⟩
  · apply orderOf_eq_of_pow_and_pow_div_prime
    · exact (hp 6).mpr (m3_six.symm ▸
        neg_one_mem_gammaDeltaReal 21 (pmOne 21) (Subgroup.mem_zpowers _))
    · intro p hprime hdiv
      have h23 : p = 2 ∨ p = 3 := by
        have hle := Nat.le_of_dvd (by decide : 0 < 6) hdiv
        interval_cases p <;> revert hprime hdiv <;> decide
      rcases h23 with rfl | rfl
      · exact fun h => cube_not_mem ((hp 3).mp h)
      · exact fun h => nontrivial_of_entry (a := -4) (b := 1) (c := -21) (d := 5)
          (by norm_num; exact m3_sq) (by decide) (by decide) ((hp 2).mp h)
  · let A : GL (Fin 2) ℝ := M3
    have ha : 0 < A.val.det := by change 0 < (M3 : Matrix (Fin 2) (Fin 2) ℝ).det; rw [M3.det_coe]; norm_num
    have hell : A.IsElliptic := by
      change (M3 : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
      rw [Matrix.discr_fin_two, M3.det_coe, trace_fin_two]
      norm_num [M3]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    let z := UpperHalfPlane.fixedPt A hell
    have hz : M3 • z = z := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt ha hell).mpr rfl
    refine ⟨.ofQuotient (Quotient.mk'' z), ?_⟩
    change Subgroup.compactifiedQuotientConj _ (.ofQuotient (Quotient.mk'' z)) = _
    rw [Subgroup.compactifiedQuotientConj_ofQuotient]
    congr 1
    change Quotient.mk _ ((projSL M3 : PSL(2, ℝ)) • z) = Quotient.mk _ z
    exact congrArg (Quotient.mk _) hz

private def M7 : SL(2, ℝ) :=
  ⟨(Real.sqrt 7)⁻¹ • !![7, 2; 21, 7], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

private theorem m7 : NormalizerLean.IsAtkinLehner 21 7 M7 :=
  ⟨1, 2, 1, 1, by decide, by norm_num [M7]⟩

private theorem m7_sq : ((M7 ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![13, 4; 42, 13] := by
  rw [sq, coe_mul, show (M7 : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt 7)⁻¹ • !![7, 2; 21, 7] from rfl]
  refine NormalizerLean.smul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7))
    (by norm_num) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem square_over : ∃ t : X1Aut 21, t ^ 2 ≠ 1 ∧
    ∀ x, forget pmOne_le_delta21 ((t ^ 2 : X1Aut 21) x) = forget pmOne_le_delta21 x := by
  let w := atkin (by decide : 7 ∣ 21) m7
  refine ⟨normalizerAut w, ?_, ?_⟩
  · intro h
    exact nontrivial_of_entry (a := 13) (b := 4) (c := 42) (d := 13)
      (by norm_num; exact m7_sq) (by decide) (by decide)
      ((pow_eq_one_iff (by decide : 7 ∣ 21) m7 2).mp h)
  · have hm : M7 ^ 2 ∈ gammaDeltaReal 21 delta21 := by
      rw [gammaDeltaReal_eq_normalizerLean]
      exact NormalizerLean.mem_GammaDeltaR_of_entries (a := 13) (b := 4) (c := 2) (d := 13)
        (by decide) (by norm_num; exact m7_sq) (delta21.mul_mem neg_one_mem_delta21
          unit8_mem_delta21) (by decide)
    have hg : ((w ^ 2 : Norm) : PSL(2, ℝ)) ∈ projectiveGroup (gammaDelta 21 delta21) := by
      change projSL M7 ^ 2 ∈ _
      rw [← map_pow, ← map_gammaDeltaReal]
      exact Subgroup.mem_map_of_mem projSL hm
    rw [← L36.normalizerAut_pow]
    intro x
    have hw := normalizerAut_descends pmOne_le_delta21 (w ^ 2) (Subgroup.le_normalizer hg) x
    exact hw.trans (congrFun (Subgroup.compactifiedQuotientConj_of_mem hg
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg))) _)

/-- The nontrivial deck transformation is a square in the modular group. -/
theorem square_deck : ∃ t : X1Aut 21, orderOf t = 4 ∧
    (∀ x, forget pmOne_le_delta21 ((t ^ 2 : X1Aut 21) x) = forget pmOne_le_delta21 x) ∧
    ∀ u, IsModular u ↔ Commute u (t ^ 2) := by
  let := (X1Group 21).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let := (gammaDelta 21 delta21).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  obtain ⟨t, hne, hover⟩ := square_over
  obtain ⟨d, hd, hfree, hdov, hmod⟩ := X1Descent.deck_involution_21
  let f := forget pmOne_le_delta21
  have he : t ^ 2 = d := by
    apply Diffeomorph.ext
    intro x
    have hram := f.isCoveringMap_iff_ramificationDegree_eq_zero.mp cover_21.2
    have hbranches := f.branchValues_eq_empty_iff.mpr hram
    have hcard : (f ⁻¹' {f x}).ncard = 2 := by
      have hy : f x ∉ f.branchValues := by rw [hbranches]; exact Set.notMem_empty _
      rw [Set.ncard_eq_toFinset_card _ (f.finite_fiber _), (f.card_fiber_eq_degree_iff _).mpr hy]
      exact cover_21.1
    have hfib : ({x, d x} : Set X) = f ⁻¹' {f x} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (f.finite_fiber (f x))
      · intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · rfl
        · obtain rfl := Set.mem_singleton_iff.mp hy
          exact hdov x
      · rw [Set.ncard_pair (hfree x).symm, hcard]
    have hm : (t ^ 2 : X1Aut 21) x ∈ f ⁻¹' {f x} := hover x
    rw [← hfib, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    refine hm.resolve_left fun hx => hne ?_
    apply Diffeomorph.ext
    have hh := cover_21.2.eq_of_comp_eq (t ^ 2 : X1Aut 21).continuous continuous_id
      (funext hover) x hx
    exact fun y => congrFun hh y
  refine ⟨t, ?_, hover, he.symm ▸ hmod⟩
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, he, ← orderOf_dvd_iff_pow_eq_one, hd]
  · intro p hp hdiv
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 2) hdiv)
    subst p
    exact hne

end

end Paper60.SectionEight.CentralMatrices
