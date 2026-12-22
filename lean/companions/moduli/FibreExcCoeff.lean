import FibreExcept
import FibreE0

/-!
# Coefficients for the exceptional fibres

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item E5 of
`queue/HANDOFF.md`.

The Weber coefficients `c_n` do not separate markings over `j = 0, 1728` (the Weber function
`c₄ c₆ x / Δ` vanishes there). We use instead the polynomials

* `excPoly1728 e = ∏_{u ∈ H} (T - λ₁ h(u e Q)²)`, `λ₁ = (j - 1728)/144`,
* `excPoly0 e = ∏_{u ∈ H} (T - λ₀ h(u e Q)³)`, `λ₀ = -(j - 1728)⁶/(1728 j)`,

with `h` the Weber value, written over `F_H` through the shifted coefficients `c^{(e)}_n`
(`sqPoly`, `cubePoly`, `scaleRoots`). On the good models of `FibreE1728`/`FibreE0`,
`λ₁ h² = x'²` and `λ₀ h³ = x'³` for the model coordinate `x'` (`wv_sq_1728`, `wv_cube_0`), so
these polynomials specialize to `∏ (T - x(u e Q)²)` on `E^ex_1728` and `∏ (T - x(u e Q)³)` on
`E^ex_0` (`exc1728_spec`, `exc0_spec`). Their coefficients are fixed by the Galois action and
permuted by the diamonds like the `c^{(e)}_n` (`excPoly1728_map_hom`, `excPoly0_map_hom`), and
equal polynomials force equal markings modulo the automorphisms
(`exists_mem_orb_of_powMarkPoly_eq`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq image_orb exists_of_mem_Hpm
    mem_Hpm_of_mem neg_one_mem_Hpm val_mul_nsmul val_neg_one_nsmul nsmul_val_nsmul_eq_zero
    val_one_nsmul neg_mem_orb)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

section PolyAlg

variable {R : Type*} [CommRing R]

/-- `f(X) f(-X)` contracted: `sqPoly (∏ (X - a)) = (-1)^N ∏ (X - a²)`. -/
def sqPoly (f : R[X]) : R[X] := contract 2 (f * f.comp (-X))

/-- `f(X) f(qX) f(q²X)` contracted: `cubePoly q (∏ (X - a)) = ∏ (X - a³)`. -/
def cubePoly (q : R) (f : R[X]) : R[X] :=
  contract 3 (f * f.comp (C q * X) * f.comp (C (q ^ 2) * X))

theorem sqPoly_prod {ι : Type*} (s : Finset ι) (a : ι → R) :
    sqPoly (∏ u ∈ s, (X - C (a u))) = C ((-1) ^ s.card) * ∏ u ∈ s, (X - C (a u ^ 2)) := by
  unfold sqPoly
  have h : (∏ u ∈ s, (X - C (a u))) * (∏ u ∈ s, (X - C (a u))).comp (-X) =
      expand R 2 (C ((-1) ^ s.card) * ∏ u ∈ s, (X - C (a u ^ 2))) := by
    rw [Polynomial.prod_comp, ← Finset.prod_mul_distrib, map_mul, map_prod, expand_C, map_pow,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [sub_comp, X_comp, C_comp, map_sub, expand_X, expand_C, map_pow, map_neg, map_one]
    ring
  rw [h, contract_expand 2 two_ne_zero]

theorem cubePoly_prod {q : R} (hq : q ^ 2 + q + 1 = 0) {ι : Type*} (s : Finset ι) (a : ι → R) :
    cubePoly q (∏ u ∈ s, (X - C (a u))) = ∏ u ∈ s, (X - C (a u ^ 3)) := by
  unfold cubePoly
  have hC : C q ^ 2 + C q + 1 = (0 : R[X]) := by
    rw [← map_pow, ← map_add, ← map_one C, ← map_add, hq, map_zero]
  have h : (∏ u ∈ s, (X - C (a u))) * (∏ u ∈ s, (X - C (a u))).comp (C q * X) *
      (∏ u ∈ s, (X - C (a u))).comp (C (q ^ 2) * X) =
      expand R 3 (∏ u ∈ s, (X - C (a u ^ 3))) := by
    rw [Polynomial.prod_comp, Polynomial.prod_comp, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [sub_comp, X_comp, C_comp, mul_comp, map_sub, expand_X, expand_C, map_pow]
    linear_combination ((C q - 1) * X ^ 3 - C (a u) * X ^ 2 * C q + C (a u) ^ 2 * X) * hC
  rw [h, contract_expand 3 three_ne_zero]

theorem cubePoly_sq {q : R} (hq : q ^ 3 = 1) (f : R[X]) : cubePoly (q ^ 2) f = cubePoly q f := by
  unfold cubePoly
  rw [show (q ^ 2) ^ 2 = q by linear_combination q * hq, mul_right_comm]

variable {S : Type*} [CommRing S]

theorem map_sqPoly (φ : R →+* S) (f : R[X]) : (sqPoly f).map φ = sqPoly (f.map φ) := by
  unfold sqPoly
  rw [map_contract two_ne_zero, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_neg,
    Polynomial.map_X]

theorem map_cubePoly (φ : R →+* S) (q : R) (f : R[X]) :
    (cubePoly q f).map φ = cubePoly (φ q) (f.map φ) := by
  unfold cubePoly
  rw [map_contract three_ne_zero]
  simp only [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_pow, map_pow]

/-- The polynomial `∑_{i ≤ N} c_i X^i`. -/
def coeffPoly (c : ℕ → R) (N : ℕ) : R[X] := ∑ i ∈ Finset.range (N + 1), C (c i) * X ^ i

theorem map_coeffPoly (φ : R →+* S) (c : ℕ → R) (N : ℕ) :
    (coeffPoly c N).map φ = coeffPoly (fun i => φ (c i)) N := by
  simp only [coeffPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]

theorem coeffPoly_eq {c : ℕ → R} {N : ℕ} {f : R[X]} (hf : f.natDegree ≤ N)
    (hc : ∀ i, c i = f.coeff i) : coeffPoly c N = f := by
  conv_rhs => rw [as_sum_range' f (N + 1) (Nat.lt_succ_of_le hf)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, C_mul_X_pow_eq_monomial]

theorem natDegree_prod_X_sub_C_le [Nontrivial R] {ι : Type*} (s : Finset ι) (a : ι → R) :
    (∏ u ∈ s, (X - C (a u))).natDegree ≤ s.card := by
  rw [natDegree_prod_of_monic _ _ (fun u _ => monic_X_sub_C (a u))]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_refl]

end PolyAlg

section ScaleRoots

variable {K : Type*} [Field K]

theorem map_scaleRoots' {S : Type*} [CommRing S] [Nontrivial S] (φ : K →+* S) (p : K[X])
    (s : K) : (p.scaleRoots s).map φ = (p.map φ).scaleRoots (φ s) := by
  by_cases hp : p = 0
  · rw [hp, zero_scaleRoots, Polynomial.map_zero, zero_scaleRoots]
  · exact map_scaleRoots p s φ (by
      rw [ne_eq, map_eq_zero_iff φ φ.injective, leadingCoeff_eq_zero]
      exact hp)

theorem scaleRoots_prod {ι : Type*} (s : Finset ι) (a : ι → K) (l : K) :
    (∏ u ∈ s, (X - C (a u)) : K[X]).scaleRoots l = ∏ u ∈ s, (X - C (a u * l)) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, one_scaleRoots]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end ScaleRoots

section Eval

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Values of the coefficients of `∏ (X - z_u)` at a rational place. -/
theorem evalAt_coeff_prod (v : Place K L) (hv : v.IsRational) {ι : Type*} (s : Finset ι)
    (z : ι → L) (hz : ∀ u, z u ∈ v.toValuationSubring) (n : ℕ) :
    (∏ u ∈ s, (X - C (z u))).coeff n ∈ v.toValuationSubring ∧
      v.evalAt ((∏ u ∈ s, (X - C (z u))).coeff n) =
        (∏ u ∈ s, (X - C (v.evalAt (z u)))).coeff n := by
  set A := v.toValuationSubring with hA
  let B : Polynomial A := ∏ u ∈ s, (X - C (⟨z u, hz u⟩ : A))
  have hB : B.map A.subtype = ∏ u ∈ s, (X - C (z u)) := by
    simp only [B, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcoeff : (∏ u ∈ s, (X - C (z u))).coeff n = ((B.coeff n : A) : L) := by
    rw [← hB, Polynomial.coeff_map]
    rfl
  have hmem : (∏ u ∈ s, (X - C (z u))).coeff n ∈ A := by
    rw [hcoeff]
    exact (B.coeff n).2
  refine ⟨hmem, ?_⟩
  apply (algebraMap K v.ResidueField).injective
  rw [v.algebraMap_evalAt hv hmem]
  have h1 : (⟨(∏ u ∈ s, (X - C (z u))).coeff n, hmem⟩ : A) = B.coeff n := Subtype.ext hcoeff
  rw [h1]
  calc residue A (B.coeff n) = (B.map (residue A)).coeff n := (Polynomial.coeff_map _ _).symm
    _ = ((∏ u ∈ s, (X - C (v.evalAt (z u)))).map (algebraMap K v.ResidueField)).coeff n := by
        have hBm : B.map (residue A) =
            (∏ u ∈ s, (X - C (v.evalAt (z u)))).map (algebraMap K v.ResidueField) := by
          simp only [B, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C]
          exact Finset.prod_congr rfl fun u _ => by rw [v.algebraMap_evalAt hv (hz u)]
        rw [hBm]
    _ = _ := Polynomial.coeff_map _ _

end Eval

section MarkPoly

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- The `x`-coordinate (`0` at the origin). -/
def xc : W.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x

theorem xc_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    xc (.some x y h : W.toAffine.Point) = x := rfl

theorem xc_neg (P : W.toAffine.Point) : xc (-P) = xc P := by
  cases P with
  | zero => rfl
  | some x y h => rw [Point.neg_some]; rfl

theorem eq_or_eq_neg_of_xc_eq {P P' : W.toAffine.Point} (hP : P ≠ 0) (hP' : P' ≠ 0)
    (h : xc P = xc P') : P' = P ∨ P' = -P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    cases P' with
    | zero => exact (hP' rfl).elim
    | some x' y' hxy' =>
      rw [xc_some, xc_some] at h
      subst h
      rcases Y_eq_of_X_eq hxy'.1 hxy.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [Point.neg_some]
        subst hy
        rfl

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- `∏_{u ∈ H} (T - x(u Q)^k)`. -/
def powMarkPoly (k : ℕ) (Q : W.toAffine.Point) : Polynomial F :=
  ∏ u : H, (X - C (xc (((u : (ZMod M)ˣ) : ZMod M).val • Q) ^ k))

theorem powMarkPoly_neg (k : ℕ) (Q : W.toAffine.Point) :
    powMarkPoly M H k (-Q) = powMarkPoly M H k Q := by
  unfold powMarkPoly
  simp only [smul_neg, xc_neg]

open scoped Classical in
theorem powMarkPoly_smul_of_mem (k : ℕ) {Q : W.toAffine.Point} (hQ : M • Q = 0)
    {h : (ZMod M)ˣ} (hh : h ∈ H) :
    powMarkPoly M H k ((h : ZMod M).val • Q) = powMarkPoly M H k Q := by
  unfold powMarkPoly
  refine Fintype.prod_equiv (Equiv.mulRight (⟨h, hh⟩ : H)) _ _ fun u => ?_
  rw [Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, val_mul_nsmul hQ]

theorem powMarkPoly_eq_of_mem (k : ℕ) {Q Q' : W.toAffine.Point} (hQ : M • Q = 0)
    (hQ' : Q' ∈ orb H Q) : powMarkPoly M H k Q' = powMarkPoly M H k Q := by
  obtain ⟨v, hv, rfl⟩ := hQ'
  obtain ⟨h, hh, rfl | rfl⟩ := exists_of_mem_Hpm H hv
  · exact powMarkPoly_smul_of_mem M H k hQ hh
  · rw [Units.val_mul, mul_comm, val_mul_nsmul hQ, Units.val_neg, Units.val_one,
      val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hQ _), powMarkPoly_neg]
    exact powMarkPoly_smul_of_mem M H k hQ hh

theorem powMarkPoly_map {F' : Type*} [Field F'] [DecidableEq F'] {W' : WeierstrassCurve F'}
    (T : W.toAffine.Point →+ W'.toAffine.Point) (r : F →+* F') (hT : ∀ P, xc (T P) = r (xc P))
    (k : ℕ) (Q : W.toAffine.Point) :
    powMarkPoly M H k (T Q) = (powMarkPoly M H k Q).map r := by
  unfold powMarkPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow r, ← map_nsmul T, hT]

open scoped Classical in
/-- **Separation modulo automorphisms.** If every `k`-th root of `x(P)^k` is the `x`-coordinate of
`γ P` for some `γ ∈ G`, equal polynomials `∏ (T - x(u Q)^k)` force `Q' ∈ ±H·γ Q`. -/
theorem exists_mem_orb_of_powMarkPoly_eq (hM2 : 2 ≤ M) (k : ℕ)
    (G : Set (W.toAffine.Point ≃+ W.toAffine.Point))
    (hG : ∀ (P : W.toAffine.Point) (z : F), z ^ k = xc P ^ k → ∃ γ ∈ G, xc (γ P) = z)
    {Q Q' : W.toAffine.Point} (hQ : addOrderOf Q = M) (hQ' : addOrderOf Q' = M)
    (h : powMarkPoly M H k Q = powMarkPoly M H k Q') : ∃ γ ∈ G, Q' ∈ orb H (γ Q) := by
  have hroot : (powMarkPoly M H k Q').eval (xc Q' ^ k) = 0 := by
    unfold powMarkPoly
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : H))
    rw [eval_sub, eval_X, eval_C, OneMemClass.coe_one, Units.val_one,
      val_one_nsmul (nsmul_of_addOrderOf_eq hQ'), sub_self]
  rw [← h] at hroot
  unfold powMarkPoly at hroot
  rw [eval_prod] at hroot
  obtain ⟨u, -, hu⟩ := Finset.prod_eq_zero_iff.1 hroot
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hu
  obtain ⟨γ, hγ, hγx⟩ := hG _ _ hu
  refine ⟨γ, hγ, ?_⟩
  have hγQ : M • γ Q = 0 := by rw [← map_nsmul, nsmul_of_addOrderOf_eq hQ, map_zero]
  have hγord : addOrderOf (γ Q) = M := by rw [AddEquiv.addOrderOf_eq, hQ]
  set P := (((u : (ZMod M)ˣ) : ZMod M).val • γ Q) with hPdef
  have hPmem : P ∈ orb H (γ Q) := ⟨u, mem_Hpm_of_mem H u.2, rfl⟩
  have hPord : addOrderOf P = M := by
    rw [hPdef, Nat.Coprime.addOrderOf_nsmul (by
      rw [hγord]; exact (ZMod.val_coe_unit_coprime (u : (ZMod M)ˣ)).symm), hγord]
  have hγP : γ ((((u : (ZMod M)ˣ) : ZMod M).val) • Q) = P := by rw [map_nsmul]
  rw [hγP] at hγx
  have hne : ∀ {R : W.toAffine.Point}, addOrderOf R = M → R ≠ 0 := by
    intro R hR h0
    rw [h0, addOrderOf_zero] at hR
    omega
  rcases eq_or_eq_neg_of_xc_eq (hne hPord) (hne hQ') hγx with h1 | h1
  · rw [h1]
    exact hPmem
  · rw [h1]
    exact neg_mem_orb H hγQ hPmem

end MarkPoly

section Count

variable {α : Type*}

/-- Counting a subtype covered by two elements. -/
theorem natCard_subtype_of_cover2 (P : α → Prop) (a b : α) (ha : P a) (hb : P b)
    (hcov : ∀ x, P x → x = a ∨ x = b) (F : Prop) [Decidable F] (hab : a = b ↔ F) :
    Nat.card {x // P x} = if F then 1 else 2 := by
  classical
  have hs : {x | P x} = ({a, b} : Set α) := by
    ext x
    constructor
    · intro hx
      rcases hcov x hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]; exact ha
      · rw [show x = b from h]; exact hb
  show Nat.card ↥{x | P x} = _
  rw [Nat.card_coe_set_eq, hs]
  split_ifs with hF
  · rw [hab.2 hF, Set.pair_eq_singleton, Set.ncard_singleton]
  · exact Set.ncard_pair fun h => hF (hab.1 h)

/-- Counting a subtype covered by three elements. -/
theorem natCard_subtype_of_cover3 (P : α → Prop) (a b c : α) (ha : P a) (hb : P b) (hc : P c)
    (hcov : ∀ x, P x → x = a ∨ x = b ∨ x = c) (F : Prop) [Decidable F] (hab : a = b ↔ F) (hac : a = c ↔ F)
    (hbc : b = c → F) : Nat.card {x // P x} = if F then 1 else 3 := by
  classical
  have hs : {x | P x} = ({a, b, c} : Set α) := by
    ext x
    constructor
    · intro hx
      rcases hcov x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · rw [h]; exact ha
      · rw [h]; exact hb
      · rw [show x = c from h]; exact hc
  show Nat.card ↥{x | P x} = _
  rw [Nat.card_coe_set_eq, hs]
  split_ifs with hF
  · rw [← hab.2 hF, ← hac.2 hF]
    simp
  · exact Set.ncard_eq_three.2 ⟨a, b, c, fun h => hF (hab.1 h), fun h => hF (hac.1 h),
      fun h => hF (hbc h), rfl⟩

end Count

section Exc

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

/-- `λ₁ = (j - 1728)/144`. -/
def lam1728 : xHFunctionFieldBar M H := (jBar M H - 1728) / 144

/-- `λ₀ = -(j - 1728)⁶/(1728 j)`. -/
def lam0 : xHFunctionFieldBar M H := -(jBar M H - 1728) ^ 6 / (1728 * jBar M H)

/-- A fixed primitive cube root of unity. -/
def q0 : ℚbar := exists_cube_root.choose

theorem q0_pow : q0 ^ 3 = 1 := exists_cube_root.choose_spec.1

theorem q0_ne : q0 ≠ 1 := exists_cube_root.choose_spec.2

theorem q0_sq_add : q0 ^ 2 + q0 + 1 = 0 := by
  have h : (q0 - 1) * (q0 ^ 2 + q0 + 1) = 0 := by linear_combination q0_pow
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 q0_ne)

/-- The cube roots of unity other than `1` are `q₀, q₀²`. -/
theorem eq_q0_or_sq {z : ℚbar} (hz : z ^ 3 = 1) (hz1 : z ≠ 1) : z = q0 ∨ z = q0 ^ 2 := by
  have hz2 : z ^ 2 + z + 1 = 0 := by
    have h : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hz1)
  have h : (z - q0) * (z - q0 ^ 2) = 0 := by
    linear_combination hz2 - z * q0_sq_add + q0_pow
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

open scoped Classical in
/-- `∏_{u ∈ H} (T - λ₁ h(u e Q)²)` over `F_H`. -/
def excPoly1728 (hM2 : 2 ≤ M) (e : (ZMod M)ˣ) : Polynomial (xHFunctionFieldBar M H) :=
  (C ((-1) ^ Fintype.card H) *
    sqPoly (coeffPoly (shiftCoeff M H κ hM2 e) (Fintype.card H))).scaleRoots (lam1728 M H)

open scoped Classical in
/-- `∏_{u ∈ H} (T - λ₀ h(u e Q)³)` over `F_H`. -/
def excPoly0 (hM2 : 2 ≤ M) (e : (ZMod M)ˣ) : Polynomial (xHFunctionFieldBar M H) :=
  (cubePoly (algebraMap ℚbar (xHFunctionFieldBar M H) q0)
    (coeffPoly (shiftCoeff M H κ hM2 e) (Fintype.card H))).scaleRoots (lam0 M H)

open scoped Classical in
theorem excPoly1728_map {L : Type*} [Field L] [Algebra ℚbar L] (hM2 : 2 ≤ M) (e : (ZMod M)ˣ)
    (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] L) (h : H → L)
    (hψ : ∀ n, ψ (shiftCoeff M H κ hM2 e n) = (∏ u : H, (X - C (h u))).coeff n) :
    (excPoly1728 M H κ hM2 e).map (ψ : xHFunctionFieldBar M H →+* L) =
      ∏ u : H, (X - C (h u ^ 2 * ψ (lam1728 M H))) := by
  have hcp : (coeffPoly (shiftCoeff M H κ hM2 e) (Fintype.card H)).map
      (ψ : xHFunctionFieldBar M H →+* L) = ∏ u : H, (X - C (h u)) := by
    rw [map_coeffPoly]
    refine coeffPoly_eq ?_ fun i => hψ i
    exact (natDegree_prod_X_sub_C_le _ _).trans (by rw [Finset.card_univ])
  unfold excPoly1728
  rw [map_scaleRoots', Polynomial.map_mul, Polynomial.map_C, map_sqPoly, hcp, sqPoly_prod,
    ← mul_assoc, ← map_mul, Finset.card_univ, map_pow, map_neg, map_one, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, map_one, one_mul, scaleRoots_prod]
  rfl

open scoped Classical in
theorem excPoly0_map {L : Type*} [Field L] [Algebra ℚbar L] (hM2 : 2 ≤ M) (e : (ZMod M)ˣ)
    (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] L) (h : H → L)
    (hψ : ∀ n, ψ (shiftCoeff M H κ hM2 e n) = (∏ u : H, (X - C (h u))).coeff n) :
    (excPoly0 M H κ hM2 e).map (ψ : xHFunctionFieldBar M H →+* L) =
      ∏ u : H, (X - C (h u ^ 3 * ψ (lam0 M H))) := by
  have hcp : (coeffPoly (shiftCoeff M H κ hM2 e) (Fintype.card H)).map
      (ψ : xHFunctionFieldBar M H →+* L) = ∏ u : H, (X - C (h u)) := by
    rw [map_coeffPoly]
    refine coeffPoly_eq ?_ fun i => hψ i
    exact (natDegree_prod_X_sub_C_le _ _).trans (by rw [Finset.card_univ])
  have hq : algebraMap ℚbar L q0 ^ 2 + algebraMap ℚbar L q0 + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (algebraMap ℚbar L), ← map_add, q0_sq_add, map_zero]
  unfold excPoly0
  rw [map_scaleRoots', map_cubePoly, hcp]
  have hψq : (ψ : xHFunctionFieldBar M H →+* L) (algebraMap ℚbar _ q0) = algebraMap ℚbar L q0 :=
    ψ.commutes q0
  rw [hψq, cubePoly_prod hq, scaleRoots_prod]
  rfl

open scoped Classical in
/-- Ring endomorphisms acting on the `c^{(e)}` act on `excPoly1728` by relabelling. -/
theorem excPoly1728_map_hom (hM2 : 2 ≤ M)
    (φ : xHFunctionFieldBar M H →+* xHFunctionFieldBar M H) (e e' : (ZMod M)ˣ)
    (hc : ∀ n, φ (shiftCoeff M H κ hM2 e n) = shiftCoeff M H κ hM2 e' n)
    (hj : φ (jBar M H) = jBar M H) :
    (excPoly1728 M H κ hM2 e).map φ = excPoly1728 M H κ hM2 e' := by
  unfold excPoly1728
  rw [map_scaleRoots', Polynomial.map_mul, Polynomial.map_C, map_sqPoly, map_coeffPoly]
  simp only [hc, map_pow, map_neg, map_one]
  congr 1
  rw [lam1728, map_div₀, map_sub, hj, map_ofNat, map_ofNat]

open scoped Classical in
theorem excPoly0_map_hom (hM2 : 2 ≤ M)
    (φ : xHFunctionFieldBar M H →+* xHFunctionFieldBar M H) (e e' : (ZMod M)ˣ)
    (hc : ∀ n, φ (shiftCoeff M H κ hM2 e n) = shiftCoeff M H κ hM2 e' n)
    (hj : φ (jBar M H) = jBar M H)
    (hq : φ (algebraMap ℚbar _ q0) = algebraMap ℚbar (xHFunctionFieldBar M H) q0 ∨
      φ (algebraMap ℚbar _ q0) = algebraMap ℚbar (xHFunctionFieldBar M H) q0 ^ 2) :
    (excPoly0 M H κ hM2 e).map φ = excPoly0 M H κ hM2 e' := by
  unfold excPoly0
  rw [map_scaleRoots', map_cubePoly, map_coeffPoly]
  simp only [hc]
  have hlam : φ (lam0 M H) = lam0 M H := by
    rw [lam0, map_div₀, map_neg, map_pow, map_sub, map_mul, hj, map_ofNat]
  rw [hlam]
  rcases hq with hq | hq
  · rw [hq]
  · rw [hq, cubePoly_sq (by rw [← map_pow, q0_pow, map_one])]

end Exc

section Weber

variable {M : ℕ} [NeZero M]

theorem tR_ne_algebraMap (p : Polynomial Kgen) (c : ℚbar) :
    tR M p ≠ algebraMap ℚbar (MR M p) c := by
  intro h
  apply RatFunc.transcendental_X (K := ℚbar)
  apply (isAlgebraic_algebraMap_iff (algebraMap Kgen (MR M p)).injective).1
  show IsAlgebraic ℚbar (tR M p)
  rw [h]
  exact isAlgebraic_algebraMap c

theorem ofJNe0Or1728_b₂ {R : Type*} [CommRing R] (j : R) :
    (WeierstrassCurve.ofJNe0Or1728 j).b₂ = (j - 1728) ^ 2 := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.ofJNe0Or1728]
  ring

/-- On the good model at `1728`: `λ₁ h(P)² = x'(P)²`. -/
theorem wv_sq_1728 [DecidableEq (MR M p1728)] (w : MR M p1728) (hw : w ^ 4 = tR M p1728 - 1728) (hw0 : w ≠ 0)
    (x y : MR M p1728) (h : (genericCurve.baseChange (MR M p1728)).toAffine.Nonsingular x y) :
    wv (genericCurve.baseChange (MR M p1728)) (.some x y h) ^ 2 * ((tR M p1728 - 1728) / 144) =
      vcXInv (vc1728 w hw0) x ^ 2 := by
  have ht0 : tR M p1728 ≠ 0 := by
    have := tR_ne_algebraMap (M := M) p1728 (0 : ℚbar)
    rwa [map_zero] at this
  rw [wv_some, genericCurve_baseChange_eq, algebraMap_jVariable_MR, ofJNe0Or1728_c₆,
    WeierstrassCurve.ofJNe0Or1728_c₄, ofJNe0Or1728_b₂, ← hw]
  simp only [vcXInv, vc1728, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp
  ring

/-- On the good model at `0`: `λ₀ h(P)³ = x'(P)³`. -/
theorem wv_cube_0 [DecidableEq (MR M p0)] (w : MR M p0) (hw : w ^ 6 = tR M p0) (hw0 : w ≠ 0)
    (x y : MR M p0) (h : (genericCurve.baseChange (MR M p0)).toAffine.Nonsingular x y) :
    wv (genericCurve.baseChange (MR M p0)) (.some x y h) ^ 3 *
        (-(tR M p0 - 1728) ^ 6 / (1728 * tR M p0)) =
      vcXInv (vc0 w hw0) x ^ 3 := by
  have hm : w ^ 6 - 1728 ≠ 0 := by
    rw [hw]
    refine sub_ne_zero.2 ?_
    have := tR_ne_algebraMap (M := M) p0 (1728 : ℚbar)
    rwa [map_ofNat] at this
  rw [wv_some, genericCurve_baseChange_eq, algebraMap_jVariable_MR, ofJNe0Or1728_c₆,
    WeierstrassCurve.ofJNe0Or1728_c₄, ofJNe0Or1728_b₂, ← hw]
  simp only [vcXInv, vc0, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp
  ring

end Weber

section Spec

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- Specialization through an embedding into a field with a rational place. -/
theorem spec_of_prod {L : Type*} [Field L] [Algebra ℚbar L] (W₀ : Place ℚbar L)
    (hrat : W₀.IsRational) (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] L) (hψ : ψ.toRingHom.IsIntegral)
    (f : xHFunctionFieldBar M H) (z : H → L) (hz : ∀ u, z u ∈ W₀.toValuationSubring) (n : ℕ)
    (hf : ψ f = (∏ u : H, (X - C (z u))).coeff n) :
    f ∈ (W₀.restrictAlong ψ hψ).toValuationSubring ∧
      (W₀.restrictAlong ψ hψ).evalAt f = (∏ u : H, (X - C (W₀.evalAt (z u)))).coeff n := by
  obtain ⟨hmem, hval⟩ := evalAt_coeff_prod W₀ hrat Finset.univ z hz n
  rw [← hf] at hmem hval
  obtain ⟨hmem', hval'⟩ := evalAt_restrictAlong ψ hψ W₀ hrat hmem
  exact ⟨hmem', hval'.trans hval⟩

open scoped Classical in
/-- **Specialization at `1728`.** -/
theorem exc1728_spec [DecidableEq ℚbar] [DecidableEq (MR M p1728)] (hM2 : 2 ≤ M) (w : MR M p1728) (hw : w ^ 4 = tR M p1728 - 1728)
    (hw0 : w ≠ 0) (W₀ : Place ℚbar (MR M p1728)) (hrat : W₀.IsRational)
    (Red : (genericCurve.baseChange (MR M p1728)).toAffine.Point →+
      (Eex1728.baseChange ℚbar).toAffine.Point)
    (hRedco : ∀ (x y : MR M p1728)
      (h : (genericCurve.baseChange (MR M p1728)).toAffine.Nonsingular x y),
      M • (Point.some x y h : (genericCurve.baseChange (MR M p1728)).toAffine.Point) = 0 →
      ∃ (hx : vcXInv (vc1728 w hw0) x ∈ W₀.toValuationSubring)
        (hy : vcYInv (vc1728 w hw0) x y ∈ W₀.toValuationSubring)
        (h' : (Eex1728.baseChange ℚbar).toAffine.Nonsingular
          (W₀.evalAt (vcXInv (vc1728 w hw0) x)) (W₀.evalAt (vcYInv (vc1728 w hw0) x y))),
        Red (.some x y h) = .some (W₀.evalAt (vcXInv (vc1728 w hw0) x))
          (W₀.evalAt (vcYInv (vc1728 w hw0) x y)) h')
    (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p1728) (hψj : ψ (jBar M H) = tR M p1728)
    (hψ : ψ.toRingHom.IsIntegral) (P' : (genericCurve.baseChange (MR M p1728)).toAffine.Point)
    (hP' : addOrderOf P' = M) (e : (ZMod M)ˣ)
    (hψe : ∀ n, ψ (shiftCoeff M H κ hM2 e n) =
      (orbitPolyW M H (genericCurve.baseChange (MR M p1728)) ((e : ZMod M).val • P')).coeff n)
    (n : ℕ) :
    (excPoly1728 M H κ hM2 e).coeff n ∈ (W₀.restrictAlong ψ hψ).toValuationSubring ∧
      (W₀.restrictAlong ψ hψ).evalAt ((excPoly1728 M H κ hM2 e).coeff n) =
        (powMarkPoly M H 2 ((e : ZMod M).val • Red P')).coeff n := by
  set Pe := (e : ZMod M).val • P' with hPe
  have hPeord : addOrderOf Pe = M := by
    rw [hPe, Nat.Coprime.addOrderOf_nsmul (by
      rw [hP']; exact (ZMod.val_coe_unit_coprime e).symm), hP']
  have hQ : ∀ u : H, addOrderOf ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe) = M := fun u => by
    rw [Nat.Coprime.addOrderOf_nsmul (by
      rw [hPeord]; exact (ZMod.val_coe_unit_coprime (u : (ZMod M)ˣ)).symm), hPeord]
  set z : H → MR M p1728 := fun u => vcXInv (vc1728 w hw0) (xc ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe)) ^ 2
    with hz
  have hu : ∀ u : H, wv (genericCurve.baseChange (MR M p1728))
      ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe) ^ 2 * ψ (lam1728 M H) = z u ∧
      z u ∈ W₀.toValuationSubring ∧
      W₀.evalAt (z u) = xc (Red ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe)) ^ 2 := by
    intro u
    have hψl : ψ (lam1728 M H) = (tR M p1728 - 1728) / 144 := by
      rw [lam1728, map_div₀, map_sub, hψj, map_ofNat, map_ofNat]
    obtain ⟨x, y, h, hxy⟩ := exists_eq_some_of_addOrderOf genericCurve M hM2 (hQ u)
    have htors := nsmul_of_addOrderOf_eq (hQ u)
    rw [hxy] at htors
    obtain ⟨hx, -, h', e1⟩ := hRedco x y h htors
    simp only [hz]
    rw [hxy, xc_some, e1, xc_some, hψl, wv_sq_1728 w hw hw0 x y h, sq,
      Place.evalAt_mul_of_mem W₀ hrat hx hx]
    exact ⟨rfl, mul_mem hx hx, by ring⟩
  have hmap := excPoly1728_map M H κ hM2 e ψ
    (fun u => wv (genericCurve.baseChange (MR M p1728)) ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe))
    (fun n => by rw [hψe n]; rfl)
  have hf : ψ ((excPoly1728 M H κ hM2 e).coeff n) = (∏ u : H, (X - C (z u))).coeff n := by
    have := Polynomial.ext_iff.1 hmap n
    simp only [Polynomial.coeff_map] at this
    rw [show ψ ((excPoly1728 M H κ hM2 e).coeff n) =
      (ψ : xHFunctionFieldBar M H →+* MR M p1728) ((excPoly1728 M H κ hM2 e).coeff n) from rfl,
      this]
    congr 2
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [(hu u).1]
  obtain ⟨hmem, hval⟩ := spec_of_prod M H W₀ hrat ψ hψ _ z (fun u => (hu u).2.1) n hf
  refine ⟨hmem, hval.trans ?_⟩
  unfold powMarkPoly
  congr 2
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [(hu u).2.2, hPe, map_nsmul, map_nsmul]

open scoped Classical in
/-- **Specialization at `0`.** -/
theorem exc0_spec [DecidableEq ℚbar] [DecidableEq (MR M p0)] (hM2 : 2 ≤ M) (w : MR M p0) (hw : w ^ 6 = tR M p0)
    (hw0 : w ≠ 0) (W₀ : Place ℚbar (MR M p0)) (hrat : W₀.IsRational)
    (Red : (genericCurve.baseChange (MR M p0)).toAffine.Point →+
      (Eex0.baseChange ℚbar).toAffine.Point)
    (hRedco : ∀ (x y : MR M p0)
      (h : (genericCurve.baseChange (MR M p0)).toAffine.Nonsingular x y),
      M • (Point.some x y h : (genericCurve.baseChange (MR M p0)).toAffine.Point) = 0 →
      ∃ (hx : vcXInv (vc0 w hw0) x ∈ W₀.toValuationSubring)
        (hy : vcYInv (vc0 w hw0) x y ∈ W₀.toValuationSubring)
        (h' : (Eex0.baseChange ℚbar).toAffine.Nonsingular
          (W₀.evalAt (vcXInv (vc0 w hw0) x)) (W₀.evalAt (vcYInv (vc0 w hw0) x y))),
        Red (.some x y h) = .some (W₀.evalAt (vcXInv (vc0 w hw0) x))
          (W₀.evalAt (vcYInv (vc0 w hw0) x y)) h')
    (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p0) (hψj : ψ (jBar M H) = tR M p0)
    (hψ : ψ.toRingHom.IsIntegral) (P' : (genericCurve.baseChange (MR M p0)).toAffine.Point)
    (hP' : addOrderOf P' = M) (e : (ZMod M)ˣ)
    (hψe : ∀ n, ψ (shiftCoeff M H κ hM2 e n) =
      (orbitPolyW M H (genericCurve.baseChange (MR M p0)) ((e : ZMod M).val • P')).coeff n)
    (n : ℕ) :
    (excPoly0 M H κ hM2 e).coeff n ∈ (W₀.restrictAlong ψ hψ).toValuationSubring ∧
      (W₀.restrictAlong ψ hψ).evalAt ((excPoly0 M H κ hM2 e).coeff n) =
        (powMarkPoly M H 3 ((e : ZMod M).val • Red P')).coeff n := by
  set Pe := (e : ZMod M).val • P' with hPe
  have hPeord : addOrderOf Pe = M := by
    rw [hPe, Nat.Coprime.addOrderOf_nsmul (by
      rw [hP']; exact (ZMod.val_coe_unit_coprime e).symm), hP']
  have hQ : ∀ u : H, addOrderOf ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe) = M := fun u => by
    rw [Nat.Coprime.addOrderOf_nsmul (by
      rw [hPeord]; exact (ZMod.val_coe_unit_coprime (u : (ZMod M)ˣ)).symm), hPeord]
  set z : H → MR M p0 := fun u => vcXInv (vc0 w hw0) (xc ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe)) ^ 3
    with hz
  have hu : ∀ u : H, wv (genericCurve.baseChange (MR M p0))
      ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe) ^ 3 * ψ (lam0 M H) = z u ∧
      z u ∈ W₀.toValuationSubring ∧
      W₀.evalAt (z u) = xc (Red ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe)) ^ 3 := by
    intro u
    have hψl : ψ (lam0 M H) = -(tR M p0 - 1728) ^ 6 / (1728 * tR M p0) := by
      rw [lam0, map_div₀, map_neg, map_pow, map_sub, map_mul, hψj, map_ofNat]
    obtain ⟨x, y, h, hxy⟩ := exists_eq_some_of_addOrderOf genericCurve M hM2 (hQ u)
    have htors := nsmul_of_addOrderOf_eq (hQ u)
    rw [hxy] at htors
    obtain ⟨hx, -, h', e1⟩ := hRedco x y h htors
    simp only [hz]
    rw [hxy, xc_some, e1, xc_some, hψl, wv_cube_0 w hw hw0 x y h, pow_three,
      Place.evalAt_mul_of_mem W₀ hrat hx (mul_mem hx hx),
      Place.evalAt_mul_of_mem W₀ hrat hx hx]
    exact ⟨rfl, mul_mem hx (mul_mem hx hx), by ring⟩
  have hmap := excPoly0_map M H κ hM2 e ψ
    (fun u => wv (genericCurve.baseChange (MR M p0)) ((((u : (ZMod M)ˣ) : ZMod M).val) • Pe))
    (fun n => by rw [hψe n]; rfl)
  have hf : ψ ((excPoly0 M H κ hM2 e).coeff n) = (∏ u : H, (X - C (z u))).coeff n := by
    have := Polynomial.ext_iff.1 hmap n
    simp only [Polynomial.coeff_map] at this
    rw [show ψ ((excPoly0 M H κ hM2 e).coeff n) =
      (ψ : xHFunctionFieldBar M H →+* MR M p0) ((excPoly0 M H κ hM2 e).coeff n) from rfl,
      this]
    congr 2
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [(hu u).1]
  obtain ⟨hmem, hval⟩ := spec_of_prod M H W₀ hrat ψ hψ _ z (fun u => (hu u).2.1) n hf
  refine ⟨hmem, hval.trans ?_⟩
  unfold powMarkPoly
  congr 2
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [(hu u).2.2, hPe, map_nsmul, map_nsmul]

end Spec

end Paper60.Descent

#print axioms Paper60.Descent.sqPoly_prod
#print axioms Paper60.Descent.cubePoly_prod
#print axioms Paper60.Descent.exists_mem_orb_of_powMarkPoly_eq
#print axioms Paper60.Descent.excPoly1728_map_hom
#print axioms Paper60.Descent.excPoly0_map_hom
#print axioms Paper60.Descent.exc1728_spec
#print axioms Paper60.Descent.exc0_spec
