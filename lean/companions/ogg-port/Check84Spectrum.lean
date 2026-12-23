import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Semisimple
import Paper60.Level63LiftFrobenius

/-! # Separation of Frobenius eigenvalues at 107 for level 84

We adapt the ratio argument in `Paper60.Level63Frobenius`. Each ratio of roots
of two Frobenius quadratics has degree at most four. The possible traces
12, 4, 18, −6 are nonzero and no two are opposites modulo 107. Reduction
of the ratio polynomial splits over the prime field. Its roots of unity
must therefore have order dividing 106, hence order one by the degree
bound and the exclusion of −1.
-/

namespace Paper60.X84
open Polynomial
noncomputable section

set_option maxHeartbeats 1500000

private def frobeniusTrace (i : Fin 4) : ℤ :=
  if i = 0 then 12 else if i = 1 then 4 else if i = 2 then 18 else -6

private def ratioPolynomial (s t : ℤ) : ℤ[X] :=
  C 107 * X ^ 4 - C (s * t) * X ^ 3 +
    C (s ^ 2 + t ^ 2 - 2 * 107) * X ^ 2 - C (s * t) * X + C 107

private theorem ratioPolynomial_natDegree_le (s t : ℤ) :
    (ratioPolynomial s t).natDegree ≤ 4 := by
  unfold ratioPolynomial
  compute_degree!

private theorem ratioPolynomial_ne_zero (s t : ℤ) : ratioPolynomial s t ≠ 0 := by
  intro h
  have hh := congrArg (eval 0) h
  simp [ratioPolynomial] at hh

variable {K : Type*} [Field K] [CharZero K]

private theorem nonzero_of_quadratic {s : ℤ} {a : K}
    (ha : a ^ 2 - (s : K) * a + 107 = 0) : a ≠ 0 := by
  rintro rfl
  norm_num at ha

private theorem ratioPolynomial_aeval_eq_zero {s t : ℤ} {a b : K}
    (ha : a ^ 2 - (s : K) * a + 107 = 0)
    (hb : b ^ 2 - (t : K) * b + 107 = 0) : aeval (a / b) (ratioPolynomial s t) = 0 := by
  let z := a / b
  have hab : z * b = a := div_mul_cancel₀ _ (nonzero_of_quadratic hb)
  have ha' : z ^ 2 * b ^ 2 - (s : K) * z * b + 107 = 0 := by
    calc
      _ = (z * b) ^ 2 - (s : K) * (z * b) + 107 := by ring
      _ = 0 := by rw [hab]; exact ha
  let c : K := (t : K) * z ^ 2 - (s : K) * z
  let d : K := z ^ 2 - 1
  have hcd : c * b = 107 * d := by
    dsimp [c, d]
    linear_combination ha' - z ^ 2 * hb
  have heq : c ^ 2 * b ^ 2 - (t : K) * c * (c * b) + 107 * c ^ 2 = 0 := by
    linear_combination c ^ 2 * hb
  rw [← mul_pow, hcd] at heq
  have hres : 107 * d ^ 2 - (t : K) * c * d + c ^ 2 = 0 := by
    apply (mul_left_cancel₀ (show (107 : K) ≠ 0 by norm_num))
    linear_combination heq
  change aeval z (ratioPolynomial s t) = 0
  simp only [ratioPolynomial, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_ofNat]
  dsimp [c, d] at hres
  linear_combination hres

private theorem map_ratioPolynomial (s t : ℤ) :
    (ratioPolynomial s t).map (Int.castRingHom (ZMod 107)) =
      X * (C (s : ZMod 107) * X - C (t : ZMod 107)) *
        (C (s : ZMod 107) - C (t : ZMod 107) * X) := by
  have hp : (107 : ZMod 107) = 0 := by decide
  simp only [ratioPolynomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_C, map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_add,
    Int.cast_sub, Int.cast_pow, Int.cast_ofNat, hp, C_0, zero_mul, mul_zero, sub_zero, add_zero,
    zero_sub, map_mul, map_add, map_pow]
  ring

private theorem residue_nonzero :
    ∀ i j : Fin 4,
      (-1 : ZMod 107) * ((frobeniusTrace i : ZMod 107) * -1 - (frobeniusTrace j : ZMod 107)) *
        ((frobeniusTrace i : ZMod 107) - (frobeniusTrace j : ZMod 107) * -1) ≠ 0 := by
  decide +kernel

private theorem totient_le (i j : Fin 4) {z : K} {n : ℕ} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hroot : aeval z (ratioPolynomial (frobeniusTrace i)
      (frobeniusTrace j)) = 0) :
    n.totient ≤ 4 ∧ cyclotomic n ℤ ∣ ratioPolynomial (frobeniusTrace i) (frobeniusTrace j) := by
  let P := ratioPolynomial (frobeniusTrace i) (frobeniusTrace j)
  let f := Int.castRingHom ℚ
  have hfinj : Function.Injective f := Int.cast_injective
  have hroot' : aeval z (P.map f) = 0 := by
    change aeval z (P.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap]
    exact hroot
  have hdvd : cyclotomic n ℚ ∣ P.map f := by
    rw [cyclotomic_eq_minpoly_rat hz hn]
    exact minpoly.dvd ℚ z hroot'
  have hPn : P.map f ≠ 0 :=
    fun h ↦ ratioPolynomial_ne_zero _ _ (Polynomial.map_injective _ hfinj (h.trans (Polynomial.map_zero f).symm))
  constructor
  · rw [← natDegree_cyclotomic n ℚ]
    exact (natDegree_le_of_dvd hdvd hPn).trans
      (natDegree_map_le.trans (ratioPolynomial_natDegree_le _ _))
  · apply (Polynomial.map_dvd_map f hfinj (cyclotomic.monic n ℤ)).mp
    rw [map_cyclotomic]
    exact hdvd

private theorem ratio_order_one (i j : Fin 4) {z : K} {n : ℕ}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (hroot : aeval z (ratioPolynomial (frobeniusTrace i) (frobeniusTrace j)) = 0) : n = 1 := by
  obtain ⟨hn4, hdvd⟩ := totient_le i j hn hz hroot
  let : Fact (Nat.Prime 107) := ⟨by decide⟩
  let : NeZero (n : ZMod 107) := ⟨by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hp
    have h106 := Nat.totient_dvd_of_dvd hp
    have hh : (107 : ℕ).totient = 106 := Nat.totient_prime (by decide)
    rw [hh] at h106
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) h106
    omega⟩
  let s : ZMod 107 := frobeniusTrace i
  let t : ZMod 107 := frobeniusTrace j
  let R : (ZMod 107)[X] := X * (C s * X - C t) * (C s - C t * X)
  have hR : cyclotomic n (ZMod 107) ∣ R := by
    have h := Polynomial.map_dvd (Int.castRingHom (ZMod 107)) hdvd
    rwa [map_cyclotomic, map_ratioPolynomial] at h
  have hR0 : R ≠ 0 := by
    intro h
    have hh := congrArg (eval (-1)) h
    apply residue_nonzero i j
    simpa only [R, s, t, eval_mul, eval_X, eval_sub, eval_C, eval_zero] using hh
  have splitLeft : (C s * X - C t).Splits := by
    apply Splits.of_natDegree_le_one
    compute_degree!
  have splitRight : (C s - C t * X).Splits := by
    apply Splits.of_natDegree_le_one
    compute_degree!
  have splitCyclo := ((Splits.X.mul splitLeft).mul splitRight).of_dvd hR0 hR
  have card : (roots (cyclotomic n (ZMod 107))).card ≠ 0 := by
    rw [← splitCyclo.natDegree_eq_card_roots, natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hn).ne'
  have roots_ne : (roots (cyclotomic n (ZMod 107))) ≠ 0 := by
    intro h
    simp [h] at card
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero roots_ne
  have rootCyclo : (cyclotomic n (ZMod 107)).IsRoot x :=
    (mem_roots ((cyclotomic.monic n (ZMod 107)).ne_zero)).mp hx
  have hxPrim := isRoot_cyclotomic_iff.mp rootCyclo
  have hx0 := hxPrim.ne_zero hn.ne'
  have hxR : R.IsRoot x := by
    obtain ⟨U, hU⟩ := hR
    rw [hU, IsRoot.def, eval_mul, rootCyclo, zero_mul]
  have hd : n ∣ 106 := hxPrim.eq_orderOf.symm ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have h2 : n = 1 ∨ n = 2 := by
    have htest : ∀ a < 107, a ∣ 106 → a.totient ≤ 4 → a = 1 ∨ a = 2 := by decide +kernel
    exact htest n (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) hd hn4
  rcases h2 with h | h
  · exact h
  subst n
  have hm : x = -1 := by
    apply (sq_eq_one_iff.mp hxPrim.pow_eq_one).resolve_left
    intro h
    have he := hxPrim.eq_orderOf
    rw [h, orderOf_one] at he
    contradiction
  rw [hm] at hxR
  apply False.elim
  apply residue_nonzero i j
  simpa only [R, s, t, IsRoot.def, eval_mul, eval_X, eval_sub, eval_C] using hxR

private def quad (s : K) : K[X] := X ^ 2 - C s * X + 107

omit [CharZero K] in
private theorem combination {a b p r : K[X]} {c : K}
    (hc : c ≠ 0) (h : a * p + b * r = C c) : IsCoprime p r := by
  refine ⟨C c⁻¹ * a, C c⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hc, C_1]

omit [CharZero K] in
private theorem quad_sep (s : K) (h : 428 - s^2 ≠ 0) : (quad s).Separable := by
  apply combination (a := 4) (b := -(2 * X - C s)) h
  simp only [quad, derivative_add, derivative_mul, derivative_X_pow,
    derivative_ofNat, derivative_X, derivative_C, map_sub, map_pow, map_ofNat]
  norm_num
  rw [map_ofNat C 2]
  ring

private theorem quad_coprime (s t : K) (h : t - s ≠ 0) : IsCoprime (quad s) (quad t) := by
  apply combination (a := C t - X) (b := X - C s) (mul_ne_zero (show (107 : K) ≠ 0 by norm_num) h)
  simp only [quad, map_sub, map_mul, map_ofNat]
  ring

private def octic (K : Type*) [Field K] : K[X] :=
  quad 12 * quad 4 * quad 18 * quad (-6)

private theorem separable_octic (K : Type*) [Field K] [CharZero K] : (octic K).Separable := by
  unfold octic
  have h12 := quad_sep (12 : K) (by norm_num)
  have h4 := quad_sep (4 : K) (by norm_num)
  have h18 := quad_sep (18 : K) (by norm_num)
  have h6 := quad_sep (-6 : K) (by norm_num)
  refine ((h12.mul h4 ?_).mul h18 (IsCoprime.mul_left ?_ ?_)).mul h6
    (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_)
  all_goals exact quad_coprime _ _ (by norm_num)


section

variable {V : Type*} [AddCommGroup V] [Module K V] (F H : Module.End K V)
  (hFH : Commute F H) (hq : F ^ 2 - H * F + 107 = 0)
  (hc : (H - 12) * (H - 4) * (H - 18) * (H + 6) = 0)

include hFH hq hc
omit [CharZero K] in
private theorem annihilates : aeval F (octic K) = 0 := by
  have e : F ^ 2 + 107 = H * F := by
    rw [← sub_eq_zero, ← hq]
    abel
  have e12 : F ^ 2 - 12 * F + 107 = (H - 12) * F := by rw [sub_mul, ← e]; abel
  have e4 : F ^ 2 - 4 * F + 107 = (H - 4) * F := by rw [sub_mul, ← e]; abel
  have e18 : F ^ 2 - 18 * F + 107 = (H - 18) * F := by rw [sub_mul, ← e]; abel
  have e6 : F ^ 2 + 6 * F + 107 = (H + 6) * F := by rw [add_mul, ← e]; abel
  have c4 : Commute F (H - 4) := hFH.sub_right (Commute.ofNat_right F 4)
  have c18 : Commute F (H - 18) := hFH.sub_right (Commute.ofNat_right F 18)
  have c6 : Commute F (H + 6) := hFH.add_right (Commute.ofNat_right F 6)
  have step (a b c : Module.End K V) (hab : Commute b c) :
      a * b * (c * F) = a * c * (b * F) := by
    rw [← mul_assoc, mul_assoc a b c, hab.eq, ← mul_assoc, mul_assoc (a * c)]
  simp only [octic, quad, map_mul, map_add, map_sub, aeval_X_pow, aeval_X, map_ofNat,
    map_neg, neg_mul, sub_neg_eq_add]
  rw [e12, e4, e18, e6, step _ _ _ c4, step _ _ _ (c18.mul_left c18),
    step _ _ _ ((c6.mul_left c6).mul_left c6), hc, zero_mul]

omit [CharZero K] in
private theorem quad_of_eigenvalue {μ : K} (hμ : F.HasEigenvalue μ) :
    ∃ i : Fin 4, μ ^ 2 - (frobeniusTrace i : K) * μ + 107 = 0 := by
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  have hs := Module.End.aeval_apply_of_mem_apply_eq_smul (p := octic K)
    (Module.End.mem_eigenspace_iff.mp hx)
  rw [annihilates F H hFH hq hc, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hs
  have h := hs.resolve_right hx0
  simp only [octic, quad, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_ofNat, mul_eq_zero] at h
  rcases h with ((h|h)|h)|h
  · exact ⟨0, by simpa [frobeniusTrace] using h⟩
  · exact ⟨1, by simpa [frobeniusTrace] using h⟩
  · exact ⟨2, by simpa [frobeniusTrace] using h⟩
  · exact ⟨3, by simpa [frobeniusTrace] using h⟩

private theorem ratio_bound [FiniteDimensional K V] : Frobenius.EigenvalueRatioBound F 1 := by
  intro μ ν hμ hν _ hfin
  obtain ⟨i, hi⟩ := quad_of_eigenvalue F H hFH hq hc hμ
  obtain ⟨j, hj⟩ := quad_of_eigenvalue F H hFH hq hc hν
  have h := IsPrimitiveRoot.orderOf (μ / ν)
  have he := ratio_order_one i j (orderOf_pos_iff.mpr hfin) h (ratioPolynomial_aeval_eq_zero hi hj)
  rw [← he]
  exact h.pow_eq_one

end

/-- A faithful finite group acted on equivariantly by Frobenius at 107
is fixed pointwise if the Hecke polynomial divides the stated quartic. -/
theorem fixed_of_hecke107 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 107 = 0)
    (hc : (H - 12) * (H - 4) * (H - 18) * (H + 6) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  have hss := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_octic K).squarefree (annihilates F H hFH hq hc)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_zero]
    by_contra h
    obtain ⟨_, hh⟩ := quad_of_eigenvalue F H hFH hq hc h
    exact nonzero_of_quadratic hh rfl
  exact Frobenius.iterate_eq_of_finite ρ σ hss (LinearMap.injective_iff_surjective.mp hinj)
    (ratio_bound F H hFH hq hc) hfaith heq g

#print axioms fixed_of_hecke107
end
end Paper60.X84
