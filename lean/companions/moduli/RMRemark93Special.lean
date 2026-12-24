import CheckSpecialPicardFaithful

/-! # Remark 9.3: the Riemann–Roch step on an arbitrary genus-four function field

Algebraic analogue of `Paper60.Yang37.five_principal_divisors` and `five_orders_impossible`
(which live on the compact Riemann surface), for a function field `F` of genus `4` over an
algebraically closed field `K` of any characteristic, in the FLT `AlgebraicCurve` framework.

Let `P, Q, R` be distinct places, `A = [Q - P]`, `B = [R - P]` in `Pic⁰`, with `B = 5 A`. Then
`[a P + b Q - (a + b) R] = -(5 a + 4 b) A`. If `3 A = 0` (resp. `7 A = 0`) the pairs
`(a, b) = (0,0), (1,1), (2,2), (3,0), (4,1)` (resp. `(0,0), (1,4), (2,1), (4,2), (7,0)`) give principal
divisors, i.e. functions in `L(7R)` with orders `a` at `P`; each forces a strict drop of
`m ↦ ℓ(7R - mP)`, so `ℓ(7R) ≥ 5`, while Riemann–Roch gives `ℓ(7R) = 7 + 1 - 4 = 4`.
-/

set_option autoImplicit false

namespace Paper60.RMRemark93

open AlgebraicCurve
open scoped IntermediateField

section Curve

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The divisor `7 R - m P`. -/
noncomputable def E (P R : Place K F) (m : ℕ) : Divisor K F :=
  (7 : ℤ) • Finsupp.single R 1 - (m : ℤ) • Finsupp.single P 1

theorem E_apply (P R : Place K F) (m : ℕ) (v : Place K F) :
    E P R m v = 7 * (Finsupp.single R (1 : ℤ) v) - m * Finsupp.single P (1 : ℤ) v := by
  rw [E, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]

theorem lSpace_E_mono (P R : Place K F) (m : ℕ) : LSpace (E P R (m + 1)) ≤ LSpace (E P R m) := by
  intro f hf
  refine mem_riemannRochSpace_iff.mpr fun v => (mem_riemannRochSpace_iff.mp hf v).imp_right ?_
  intro h
  refine le_trans ?_ h
  rw [E_apply, E_apply]
  have : 0 ≤ Finsupp.single P (1 : ℤ) v := by
    classical
    simp only [Finsupp.single_apply]
    split <;> decide
  push_cast
  nlinarith

/-- A function with divisor `a P + b Q - (a + b) R` lies in `L(7R - aP)` but not in
`L(7R - (a+1)P)`. -/
theorem mem_E_and_not_mem (P Q R : Place K F) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (a b : ℕ) (hab : a + b ≤ 7) (f : F) (hf : f ≠ 0)
    (hord : ∀ v, v.ord f = (a : ℤ) * Finsupp.single P (1 : ℤ) v +
      (b : ℤ) * Finsupp.single Q (1 : ℤ) v - ((a + b : ℕ) : ℤ) * Finsupp.single R (1 : ℤ) v) :
    f ∈ LSpace (E P R a) ∧ f ∉ LSpace (E P R (a + 1)) := by
  classical
  constructor
  · refine mem_riemannRochSpace_iff.mpr fun v => Or.inr ?_
    rw [hord, E_apply]
    by_cases hvP : v = P
    · subst hvP
      simp [Finsupp.single_apply, hPQ, hPR]
    by_cases hvQ : v = Q
    · subst hvQ
      simp [Finsupp.single_apply, Ne.symm hPQ, hQR]
    by_cases hvR : v = R
    · subst hvR
      simp [Finsupp.single_apply, Ne.symm hPR, Ne.symm hQR]
      push_cast
      omega
    · simp [Finsupp.single_apply, Ne.symm hvP, Ne.symm hvQ, Ne.symm hvR]
  · intro h
    have h' := (mem_riemannRochSpace_iff.mp h P).resolve_left hf
    rw [hord, E_apply] at h'
    simp [Finsupp.single_apply, hPQ, hPR] at h'

/-- `Pic0.mk` as an additive homomorphism. -/
noncomputable def mkH : Divisor.degZero (K := K) (F := F) →+ Pic0 K F := QuotientAddGroup.mk' _

theorem mkH_apply (d : Divisor.degZero (K := K) (F := F)) : mkH d = Pic0.mk d := rfl

/-- The degree-zero class of `Q - P` and of `R - P` determine the classes of `aP + bQ - (a+b)R`. -/
theorem principal_of_class (P Q R : Place K F)
    (dQP dRP : Divisor.degZero (K := K) (F := F))
    (hQP : (dQP : Divisor K F) = Finsupp.single Q 1 - Finsupp.single P 1)
    (hRP : (dRP : Divisor K F) = Finsupp.single R 1 - Finsupp.single P 1)
    (a b : ℕ) (h0 : Pic0.mk (a • (-dRP) + b • (dQP - dRP)) = 0) :
    ∃ f : F, f ≠ 0 ∧ ∀ v, v.ord f = (a : ℤ) * Finsupp.single P (1 : ℤ) v +
      (b : ℤ) * Finsupp.single Q (1 : ℤ) v - ((a + b : ℕ) : ℤ) * Finsupp.single R (1 : ℤ) v := by
  have hp := (QuotientAddGroup.eq_zero_iff _).mp h0
  rw [AddSubgroup.mem_addSubgroupOf] at hp
  obtain ⟨f, hf, heq⟩ := hp
  refine ⟨f, hf, fun v => ?_⟩
  have e := heq v
  rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_neg,
    AddSubgroup.coe_sub, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.neg_apply, Finsupp.sub_apply, hQP, hRP, Finsupp.sub_apply, Finsupp.sub_apply,
    nsmul_eq_mul, nsmul_eq_mul] at e
  rw [← e]
  push_cast
  ring

theorem degree_E [IsAlgClosed K] [IsCurveOver K F] (P R : Place K F) (m : ℕ) :
    (E P R m).degree = 7 - m := by
  rw [E, map_sub, map_zsmul, map_zsmul, Divisor.degree_single, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed]
  simp

/-- **Riemann–Roch step.** On a genus-four function field over an algebraically closed field, three
distinct places with `[R - P] = 5 [Q - P]` and `3 [Q - P] = 0` or `7 [Q - P] = 0` cannot exist. -/
theorem five_orders_impossible [IsAlgClosed K]
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) (hg : genusFF K F = 4)
    (P Q R : Place K F) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (dQP dRP : Divisor.degZero (K := K) (F := F))
    (hQP : (dQP : Divisor K F) = Finsupp.single Q 1 - Finsupp.single P 1)
    (hRP : (dRP : Divisor K F) = Finsupp.single R 1 - Finsupp.single P 1)
    (hrel : Pic0.mk dRP = (5 : ℕ) • Pic0.mk dQP)
    (hsmall : (3 : ℕ) • Pic0.mk dQP = 0 ∨ (7 : ℕ) • Pic0.mk dQP = 0) : False := by
  obtain ⟨x, hx, hfin⟩ := hF
  have : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  have := (finiteDimensional_lSpace_zero_and_ell_zero_eq_one_of_isAlgClosed_of_transcendental
    K x hx hfin).1
  obtain ⟨t, ht, hft, hst⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  -- `e m = ℓ(7R - mP)`
  let e : ℕ → ℕ := fun m => ell (E P R m)
  have hmono (m : ℕ) : e (m + 1) ≤ e m := by
    have := finiteDimensional_lSpace (E P R m)
    exact Submodule.finrank_mono (lSpace_E_mono P R m)
  have h0 : e 0 = 4 := by
    have he := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable K t ht hft hst
      (E P R 0) (by rw [degree_E, hg]; norm_num)
    rw [degree_E, hg] at he
    change (ell (E P R 0) : ℤ) = _ at he
    change ell (E P R 0) = 4
    push_cast at he
    omega
  have h8 : e 8 = 0 := ell_eq_zero_of_degree_neg (by rw [degree_E]; norm_num)
  have hdrop (a b : ℕ) (hab : a + b ≤ 7)
      (hz : Pic0.mk (a • (-dRP) + b • (dQP - dRP)) = 0) : e (a + 1) < e a := by
    obtain ⟨f, hf, hord⟩ := principal_of_class P Q R dQP dRP hQP hRP a b hz
    obtain ⟨h1, h2⟩ := mem_E_and_not_mem P Q R hPQ hPR hQR a b hab f hf hord
    have := finiteDimensional_lSpace (E P R a)
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne (lSpace_E_mono P R a) (fun h => h2 (h ▸ h1))
  have hcls (a b : ℕ) : Pic0.mk (a • (-dRP) + b • (dQP - dRP)) =
      a • (-((5 : ℕ) • Pic0.mk dQP)) + b • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) := by
    rw [← mkH_apply, map_add, map_nsmul, map_nsmul, map_neg, map_sub, mkH_apply, mkH_apply, hrel]
  have m0 := hmono 0
  have m1 := hmono 1
  have m2 := hmono 2
  have m3 := hmono 3
  have m4 := hmono 4
  have m5 := hmono 5
  have m6 := hmono 6
  have m7 := hmono 7
  rcases hsmall with h3 | h7
  · have d0 := hdrop 0 0 (by norm_num) (by rw [hcls]; simp)
    have d1 := hdrop 1 1 (by norm_num) (by
      rw [hcls]
      have : (1 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (1 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((3 : ℕ) • ((3 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h3, smul_zero, neg_zero])
    have d2 := hdrop 2 2 (by norm_num) (by
      rw [hcls]
      have : (2 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (2 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((6 : ℕ) • ((3 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h3, smul_zero, neg_zero])
    have d3 := hdrop 3 0 (by norm_num) (by
      rw [hcls]
      have : (3 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (0 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((5 : ℕ) • ((3 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h3, smul_zero, neg_zero])
    have d4 := hdrop 4 1 (by norm_num) (by
      rw [hcls]
      have : (4 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (1 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((8 : ℕ) • ((3 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h3, smul_zero, neg_zero])
    simp only [Nat.reduceAdd, zero_add] at m0 m1 m2 m3 m4 m5 m6 m7 d0 d1 d2 d3 d4
    omega
  · have d0 := hdrop 0 0 (by norm_num) (by rw [hcls]; simp)
    have d1 := hdrop 1 4 (by norm_num) (by
      rw [hcls]
      have : (1 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (4 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((3 : ℕ) • ((7 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h7, smul_zero, neg_zero])
    have d2 := hdrop 2 1 (by norm_num) (by
      rw [hcls]
      have : (2 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (1 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((2 : ℕ) • ((7 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h7, smul_zero, neg_zero])
    have d4 := hdrop 4 2 (by norm_num) (by
      rw [hcls]
      have : (4 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (2 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((4 : ℕ) • ((7 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h7, smul_zero, neg_zero])
    have d7 := hdrop 7 0 (by norm_num) (by
      rw [hcls]
      have : (7 : ℕ) • (-((5 : ℕ) • Pic0.mk dQP)) +
          (0 : ℕ) • (Pic0.mk dQP - (5 : ℕ) • Pic0.mk dQP) = -((5 : ℕ) • ((7 : ℕ) • Pic0.mk dQP)) := by
        abel
      rw [this, h7, smul_zero, neg_zero])
    simp only [Nat.reduceAdd, zero_add] at m0 m1 m2 m3 m4 m5 m6 m7 d0 d1 d2 d4 d7
    omega

end Curve

end Paper60.RMRemark93

#print axioms Paper60.RMRemark93.five_orders_impossible
