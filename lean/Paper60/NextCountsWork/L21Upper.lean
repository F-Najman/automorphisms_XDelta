import Paper60.NextCountsWork.L21Stab
import Paper60.Exceptional37Work.BaseModelDegree

/-!
# A genus-three function field with `y² = x⁷ + 69 x⁴ + 1008 x` has at most twelve automorphisms

Let `F / ℂ` be a function field of genus three containing `x` transcendental and `y` with
`y² = x⁷ + 69 x⁴ + 1008 x`.  The subfield `ℂ(x, y)` already has genus three (Tau Ceti), so
`F = ℂ(x, y)` and `[F : ℂ(x)] = 2` by the Hurwitz formula.  Every automorphism preserves `ℂ(x)`
(Tau Ceti), hence acts on `x` by a Möbius transformation preserving the branch locus; by
`L21.stabilizer`, `(σ x)³ = x³` or `(σ x · x)³ = 1008`.  So the restriction to `ℂ(x)` has at most
six values, and its kernel has order two.
-/

namespace Paper60.L21

open Polynomial IntermediateField TauCeti
open scoped IntermediateField
open Paper60.Base37.Upper (exists_mobius aeval_mem_adjoin algebraMap_ratFunc_sexticPoly)

noncomputable section

/-- The model polynomial. -/
def octPoly : ℂ[X] := X ^ 7 + C 69 * X ^ 4 + C 1008 * X

/-- The binary octic `Fh (aX + b) (cX + d)` as a polynomial. -/
def Gpoly (a b c d : ℂ) : ℂ[X] :=
  (C a * X + C b) ^ 7 * (C c * X + C d) + C 69 * (C a * X + C b) ^ 4 * (C c * X + C d) ^ 4 +
    C 1008 * (C a * X + C b) * (C c * X + C d) ^ 7

theorem eval_octPoly (w : ℂ) : octPoly.eval w = octic w := by simp [octPoly, octic]

theorem eval_Gpoly (a b c d w : ℂ) : (Gpoly a b c d).eval w = Fh (a * w + b) (c * w + d) := by
  simp [Gpoly, Fh]

theorem natDegree_octPoly : octPoly.natDegree = 7 := by
  unfold octPoly; compute_degree!

theorem natDegree_Gpoly_le (a b c d : ℂ) : (Gpoly a b c d).natDegree ≤ 8 := by
  unfold Gpoly; compute_degree

theorem octPoly_ne_zero : octPoly ≠ 0 := by
  intro h
  have := natDegree_octPoly
  rw [h, natDegree_zero] at this
  norm_num at this

theorem squarefree_octPoly : Squarefree octPoly := by
  apply Polynomial.Separable.squarefree
  refine ⟨C (-253 / 642978) * X ^ 2 + C (-137 / 8817984) * X ^ 5,
    C (1 / 1008) + C (2507 / 20575296) * X ^ 3 + C (137 / 61725888) * X ^ 6, ?_⟩
  simp only [octPoly, derivative_add, derivative_mul, derivative_X_pow, derivative_C,
    derivative_X]
  apply Polynomial.funext
  intro w
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero]
  push_cast
  ring

/-- `G D² = N² f` with `N, D` coprime and `deg G ≤ 8` forces `G = λ f`. -/
theorem eq_smul_of_mul_sq {G N D : ℂ[X]} (hG : G ≠ 0) (hGdeg : G.natDegree ≤ 8)
    (hcop : IsCoprime N D) (h : G * D ^ 2 = N ^ 2 * octPoly) :
    ∃ lam : ℂ, G = C lam * octPoly := by
  have hD : D ^ 2 ∣ octPoly := by
    have h1 : D ^ 2 ∣ N ^ 2 * octPoly := ⟨G, by rw [← h]; ring⟩
    exact (IsCoprime.pow hcop).symm.dvd_of_dvd_mul_left h1
  have hDu : IsUnit D := squarefree_octPoly D (by rw [← sq]; exact hD)
  obtain ⟨d0, hd0, hDd⟩ := Polynomial.isUnit_iff.mp hDu
  have hd0' : d0 ≠ 0 := hd0.ne_zero
  have hN : N ≠ 0 := by
    rintro rfl
    rw [← hDd] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_eq_zero, pow_eq_zero_iff, C_eq_zero] at h
    tauto
  have hdeg : (N ^ 2 * octPoly).natDegree ≤ 8 := by
    rw [← h, ← hDd, ← C_pow, natDegree_mul_C (pow_ne_zero _ hd0')]
    exact hGdeg
  rw [natDegree_mul (pow_ne_zero _ hN) octPoly_ne_zero, natDegree_pow,
    natDegree_octPoly] at hdeg
  have hN0 : N.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at hN0
  obtain ⟨n0, rfl⟩ := hN0
  refine ⟨n0 ^ 2 / d0 ^ 2, ?_⟩
  rw [← hDd] at h
  have hc : C (d0 ^ 2) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hd0')
  apply mul_right_cancel₀ hc
  rw [← C_pow, ← C_pow] at h
  calc G * C (d0 ^ 2) = C (n0 ^ 2) * octPoly := h
    _ = C (n0 ^ 2 / d0 ^ 2) * octPoly * C (d0 ^ 2) := by
      rw [mul_comm _ (C (d0 ^ 2)), ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (pow_ne_zero _ hd0')]

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- `y` is not a rational function of `x`. -/
theorem not_mem_adjoin {x y : F} (hx : Transcendental ℂ x) (hy : y ^ 2 = aeval x octPoly) :
    y ∉ ℂ⟮x⟯ := by
  intro hyK
  set e := RatFunc.algEquivOfTranscendental x hx
  obtain ⟨r, hr⟩ := e.surjective ⟨y, hyK⟩
  have hyr : y = aeval x r.num / aeval x r.denom := by
    have := RatFunc.algEquivOfTranscendental_apply x hx r
    rw [hr] at this
    exact this
  have hD : aeval x r.denom ≠ 0 := by
    intro h0
    exact r.denom_ne_zero ((transcendental_iff.mp hx) _ h0)
  rw [hyr, div_pow, div_eq_iff (pow_ne_zero _ hD)] at hy
  have hpoly : r.num ^ 2 = r.denom ^ 2 * octPoly := by
    have : aeval x (r.num ^ 2 - r.denom ^ 2 * octPoly) = 0 := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination hy
    exact sub_eq_zero.mp ((transcendental_iff.mp hx) _ this)
  have hcop := RatFunc.isCoprime_num_denom r
  have hdvd : r.denom ^ 2 ∣ r.num ^ 2 := ⟨octPoly, hpoly⟩
  have hDu : IsUnit (r.denom ^ 2) := (IsCoprime.pow hcop).symm.isUnit_of_dvd' dvd_rfl hdvd
  obtain ⟨d0, hd0, hDd⟩ := Polynomial.isUnit_iff.mp hDu
  have hd0' : d0 ≠ 0 := hd0.ne_zero
  have hf : octPoly = C d0⁻¹ * r.num * r.num := by
    rw [mul_assoc, ← sq, hpoly, ← hDd, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd0', C_1, one_mul]
  have hNu : IsUnit r.num := squarefree_octPoly r.num ⟨C d0⁻¹, by rw [hf]; ring⟩
  obtain ⟨n0, -, hNn⟩ := Polynomial.isUnit_iff.mp hNu
  have := natDegree_octPoly
  rw [hf, ← hNn, ← C_mul, ← C_mul, natDegree_C] at this
  norm_num at this

/-- Every element of `F` is `p + q y` with `p, q ∈ ℂ(x)`. -/
theorem exists_decomp {x y : F} (hx : Transcendental ℂ x) (hdeg : Module.finrank ℂ⟮x⟯ F = 2)
    (hy : y ^ 2 = aeval x octPoly) (w : F) :
    ∃ p q : ℂ⟮x⟯, w = (p : F) + (q : F) * y := by
  have hyK := not_mem_adjoin hx hy
  have hli : LinearIndependent ℂ⟮x⟯ ![(1 : F), y] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    apply hyK
    rw [← ha, Algebra.smul_def, mul_one]
    exact a.2
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hdeg])
  have hw : w ∈ Submodule.span ℂ⟮x⟯ (Set.range ![(1 : F), y]) := by rw [hspan]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hw
  obtain ⟨p, q, hpq⟩ := hw
  refine ⟨p, q, ?_⟩
  rw [← hpq, Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

section Field

variable (hF : IsFunctionField ℂ F) (hex : IsIntegrallyClosedIn ℂ F) (hg : 2 ≤ genus ℂ F)
  {x y : F} (hx : Transcendental ℂ x) (hdeg : Module.finrank ℂ⟮x⟯ F = 2)
  (hy : y ^ 2 = aeval x octPoly)

include hF hex hg hx hdeg in
theorem preserves (σ : F ≃ₐ[ℂ] F) {t : F} : σ t ∈ ℂ⟮x⟯ ↔ t ∈ ℂ⟮x⟯ := by
  have hmap := map_adjoin_eq_self_of_finrank_adjoin_eq_two hF hex hg hx hdeg σ
  constructor
  · intro h
    rw [← hmap, IntermediateField.mem_map] at h
    obtain ⟨s, hs, hst⟩ := h
    have : s = t := σ.injective hst
    rwa [← this]
  · intro h
    rw [← hmap, IntermediateField.mem_map]
    exact ⟨t, h, rfl⟩

include hF hex hg hx hdeg hy in
/-- **Every automorphism satisfies `(σ x)³ = x³` or `(σ x · x)³ = 1008`.** -/
theorem sigma_x (σ : F ≃ₐ[ℂ] F) : (σ x) ^ 3 = x ^ 3 ∨ (σ x * x) ^ 3 = 1008 := by
  obtain ⟨a, b, c, d, hdet, hσ⟩ := exists_mobius hF hex hg hx hdeg σ
  set P := algebraMap ℂ F a * x + algebraMap ℂ F b with hP
  set Q := algebraMap ℂ F c * x + algebraMap ℂ F d with hQdef
  have hPa : P = aeval x (C a * X + C b) := by
    simp [hP]
  have hQa : Q = aeval x (C c * X + C d) := by
    simp [hQdef]
  have hQ : Q ≠ 0 := by
    rw [hQa]
    intro h0
    have h1 := (transcendental_iff.mp hx) _ h0
    have h2 := congrArg (·.coeff 1) h1
    have h3 := congrArg (·.coeff 0) h1
    simp at h2 h3
    have hc : c = 0 := h2
    have hd : d = 0 := h3
    exact hdet (by rw [hc, hd]; ring)
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : aeval x octPoly = 0 := by rw [← hy]; ring
    exact octPoly_ne_zero ((transcendental_iff.mp hx) _ this)
  set w := Q ^ 4 * σ y with hwdef
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) ((map_ne_zero σ).mpr hy0)
  have hσx : σ x = P / Q := by rw [eq_div_iff hQ]; exact hσ
  have hwsq : w ^ 2 = aeval x (Gpoly a b c d) := by
    have hσy : (σ y) ^ 2 = aeval (σ x) octPoly := by
      rw [← map_pow, hy, aeval_algHom_apply]
    rw [hwdef, mul_pow, hσy, hσx]
    simp only [octPoly, Gpoly, map_add, map_mul, map_pow, aeval_C, aeval_X]
    rw [← hP, ← hQdef]
    simp only [Algebra.algebraMap_eq_smul_one]
    field_simp
  have h2F : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℂ F)).mpr (two_ne_zero (α := ℂ))
    rwa [map_ofNat] at this
  obtain ⟨p, q, hpq⟩ := exists_decomp hx hdeg hy w
  have hyK := not_mem_adjoin hx hy
  have hGK : aeval x (Gpoly a b c d) ∈ ℂ⟮x⟯ := aeval_mem_adjoin x _
  have hfK : aeval x octPoly ∈ ℂ⟮x⟯ := aeval_mem_adjoin x _
  have hpq0 : (p : F) * (q : F) = 0 := by
    by_contra hne
    apply hyK
    have : y = (aeval x (Gpoly a b c d) - (p : F) ^ 2 - (q : F) ^ 2 * aeval x octPoly) /
        (2 * ((p : F) * q)) := by
      rw [eq_div_iff (mul_ne_zero h2F hne), ← hwsq, hpq, ← hy]
      ring
    rw [this]
    exact div_mem (sub_mem (sub_mem hGK (pow_mem p.2 2)) (mul_mem (pow_mem q.2 2) hfK))
      (mul_mem (ofNat_mem _ 2) (mul_mem p.2 q.2))
  rcases mul_eq_zero.mp hpq0 with hp | hq
  · rw [hp, zero_add] at hpq
    have hGq : aeval x (Gpoly a b c d) = (q : F) ^ 2 * aeval x octPoly := by
      rw [← hwsq, hpq, mul_pow, hy]
    set e := RatFunc.algEquivOfTranscendental x hx
    obtain ⟨r, hr⟩ := e.surjective q
    have hqr : (q : F) = aeval x r.num / aeval x r.denom := by
      rw [← hr]; exact RatFunc.algEquivOfTranscendental_apply x hx r
    have hD : aeval x r.denom ≠ 0 := by
      intro h0
      exact r.denom_ne_zero ((transcendental_iff.mp hx) _ h0)
    have hpoly : Gpoly a b c d * r.denom ^ 2 = r.num ^ 2 * octPoly := by
      have : aeval x (Gpoly a b c d * r.denom ^ 2 - r.num ^ 2 * octPoly) = 0 := by
        simp only [map_sub, map_mul, map_pow]
        rw [hGq, hqr]
        field_simp
        ring
      exact sub_eq_zero.mp ((transcendental_iff.mp hx) _ this)
    have hG0 : Gpoly a b c d ≠ 0 := by
      intro h0
      apply hw0
      have : w ^ 2 = 0 := by rw [hwsq, h0, map_zero]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    obtain ⟨lam, hlam⟩ := eq_smul_of_mul_sq hG0 (natDegree_Gpoly_le a b c d)
      (RatFunc.isCoprime_num_denom r) hpoly
    have hid : ∀ w : ℂ, Fh (a * w + b) (c * w + d) = lam * octic w := by
      intro w
      rw [← eval_Gpoly, hlam, eval_mul, eval_C, eval_octPoly]
    have hσ' : σ x * (algebraMap ℂ F c * x + algebraMap ℂ F d) =
        algebraMap ℂ F a * x + algebraMap ℂ F b := hσ
    rcases stabilizer a b c d lam hdet hid with ⟨hb, hc, had⟩ | ⟨ha, hd, hbc⟩
    · left
      have hd0 : d ≠ 0 := by rintro rfl; apply hdet; rw [hc]; ring
      have hd' : algebraMap ℂ F d ≠ 0 := by simpa using hd0
      rw [hb, hc] at hσ'
      simp only [map_zero, zero_mul, zero_add, add_zero] at hσ'
      have h3 : (σ x) ^ 3 * (algebraMap ℂ F d) ^ 3 = x ^ 3 * (algebraMap ℂ F d) ^ 3 := by
        have : (σ x * algebraMap ℂ F d) ^ 3 = (algebraMap ℂ F a * x) ^ 3 := by rw [hσ']
        rw [mul_pow, mul_pow, ← map_pow (algebraMap ℂ F) a, had, map_pow] at this
        rw [this]; ring
      exact mul_right_cancel₀ (pow_ne_zero 3 hd') h3
    · right
      have hc0 : c ≠ 0 := by rintro rfl; apply hdet; rw [ha]; ring
      have hc' : algebraMap ℂ F c ≠ 0 := by simpa using hc0
      rw [ha, hd] at hσ'
      simp only [map_zero, zero_mul, zero_add, add_zero] at hσ'
      have h3 : (σ x * x) ^ 3 * (algebraMap ℂ F c) ^ 3 = 1008 * (algebraMap ℂ F c) ^ 3 := by
        have : (σ x * (algebraMap ℂ F c * x)) ^ 3 = (algebraMap ℂ F b) ^ 3 := by rw [hσ']
        rw [← map_pow, hbc, map_mul, map_pow, map_ofNat] at this
        rw [← this]; ring
      exact mul_right_cancel₀ (pow_ne_zero 3 hc') h3
  · exfalso
    rw [hq, zero_mul, add_zero] at hpq
    apply hyK
    rw [← preserves hF hex hg hx hdeg σ]
    have hσy : σ y = (p : F) / Q ^ 4 := by
      rw [eq_div_iff (pow_ne_zero _ hQ), ← hpq, hwdef]; ring
    rw [hσy]
    exact div_mem p.2 (pow_mem (by rw [hQa]; exact aeval_mem_adjoin x _) 4)

include hF hex hg hx hdeg hy in
/-- **At most twelve automorphisms**, given `[F : ℂ(x)] = 2`. -/
theorem card_algEquiv_le_twelve : Nat.card (F ≃ₐ[ℂ] F) ≤ 12 := by
  classical
  have : FiniteDimensional ℂ⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  set φ := restrictAdjoinHom hF hex hg hx hdeg with hφ
  have hker : Nat.card φ.ker = 2 := by
    rw [hφ, ker_restrictAdjoinHom]
    exact IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two _ hdeg
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (isAlgebraic_zero)
  -- the polynomial `(T³ - x³)(x³ T³ - 1008)`
  set pT : F[X] := (X ^ 3 - C (x ^ 3)) * (C (x ^ 3) * X ^ 3 - C 1008) with hpT
  have hpT0 : pT ≠ 0 := by
    have h1 : (X ^ 3 - C (x ^ 3) : F[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
    have h2 : (C (x ^ 3) * X ^ 3 - C 1008 : F[X]) ≠ 0 := by
      intro h
      have := congrArg (fun p : F[X] => p.coeff 3) h
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow, ite_true, mul_one, coeff_C,
        OfNat.ofNat_ne_zero, ite_false, sub_zero, coeff_zero] at this
      exact hx0 (pow_eq_zero_iff (by norm_num) |>.mp this)
    exact mul_ne_zero h1 h2
  have hdegT : pT.natDegree ≤ 6 := by
    rw [hpT]; compute_degree
  have hrange : Nat.card φ.range ≤ 6 := by
    let g : φ.range → {t : F // t ∈ pT.roots.toFinset} := fun τ =>
      ⟨((τ : ℂ⟮x⟯ ≃ₐ[ℂ] ℂ⟮x⟯) (AdjoinSimple.gen ℂ x) : F), by
        obtain ⟨σ, hσ⟩ := τ.2
        rw [← hσ, hφ, coe_restrictAdjoinHom_apply, AdjoinSimple.coe_gen,
          Multiset.mem_toFinset, mem_roots hpT0, IsRoot, hpT]
        simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C]
        rcases sigma_x hF hex hg hx hdeg hy σ with h | h
        · rw [h, sub_self, zero_mul]
        · rw [show x ^ 3 * σ x ^ 3 = (σ x * x) ^ 3 by ring, h]
          simp⟩
    have hg : Function.Injective g := by
      intro τ1 τ2 h
      have h' := congrArg Subtype.val h
      apply Subtype.ext
      apply AlgEquiv.coe_toAlgHom_injective
      apply IntermediateField.adjoin_algHom_ext
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact Subtype.ext h'
    have hcard : Nat.card {t : F // t ∈ pT.roots.toFinset} ≤ 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' pT).trans hdegT)
    exact (Nat.card_le_card_of_injective g hg).trans hcard
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker] at h
  rw [h]
  omega

end Field

section Model

variable {E : Type*} [Field E] [Algebra ℂ E]

variable {x y : E} (hx : Transcendental ℂ x) (hgen : ℂ⟮y, x⟯ = ⊤)
  (hy : y ^ 2 = aeval x octPoly)

include hgen hy in
theorem model_facts :
    letI := ratFuncAlgebraOfTranscendental hx
    FiniteDimensional (RatFunc ℂ) E ∧ Module.finrank (RatFunc ℂ) E = 2 ∧
      IsIntegrallyClosedIn ℂ E ∧ genus ℂ E = 3 := by
  letI := ratFuncAlgebraOfTranscendental hx
  haveI := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have hgen' : (RatFunc ℂ)⟮y⟯ = ⊤ := adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hx hgen
  have hy' : y ^ 2 = algebraMap (RatFunc ℂ) E (algebraMap ℂ[X] (RatFunc ℂ) octPoly) := by
    rw [algebraMap_ratFunc_sexticPoly hx]; exact hy
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hdeg : 0 < octPoly.natDegree := by rw [natDegree_octPoly]; norm_num
  obtain ⟨hfin, hsep⟩ :=
    finiteDimensional_and_isSeparable_of_sq_eq h2 squarefree_octPoly hdeg hgen' hy'
  refine ⟨hfin, finrank_ratFunc_eq_two_of_sq_eq squarefree_octPoly hdeg hgen' hy',
    isIntegrallyClosedIn_of_sq_eq h2 squarefree_octPoly hdeg hgen' hy', ?_⟩
  rw [genus_eq_of_sq_eq h2 squarefree_octPoly hdeg hgen' hy', natDegree_octPoly]

include hx hgen hy in
theorem finrank_adjoin_eq_two : Module.finrank ℂ⟮x⟯ E = 2 := by
  letI := ratFuncAlgebraOfTranscendental hx
  haveI := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have h := finrank_adjoin_algebraMap_X (k := ℂ) (F := E)
  rw [algebraMap_ratFuncAlgebraOfTranscendental_X hx] at h
  rw [h]
  exact (model_facts hx hgen hy).2.1

include hx hgen hy in
theorem isFunctionField_of_model : IsFunctionField ℂ E := by
  have := finrank_adjoin_eq_two hx hgen hy
  haveI : FiniteDimensional ℂ⟮x⟯ E := Module.finite_of_finrank_pos (by omega)
  exact IsFunctionField.of_finiteDimensional_adjoin hx

end Model

/-- **In a genus-three function field, `y² = x⁷ + 69x⁴ + 1008x` generates everything.** -/
theorem adjoin_eq_top_of_model (hF : IsFunctionField ℂ F) (hex : IsIntegrallyClosedIn ℂ F)
    (hg : genus ℂ F = 3) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x octPoly) : ℂ⟮y, x⟯ = ⊤ := by
  set L : IntermediateField ℂ F := ℂ⟮y, x⟯ with hL
  have hxL : x ∈ L := subset_adjoin ℂ _ (by simp)
  have hyL : y ∈ L := subset_adjoin ℂ _ (by simp)
  let x' : L := ⟨x, hxL⟩
  let y' : L := ⟨y, hyL⟩
  have hx' : Transcendental ℂ x' := fun h => hx (h.algHom L.val)
  have hgen' : ℂ⟮y', x'⟯ = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have hmap : (ℂ⟮y', x'⟯).map L.val = L := by
      rw [IntermediateField.adjoin_map]
      show _ = ℂ⟮y, x⟯
      congr 1
      simp [Set.image_insert_eq, x', y']
    have ht : (t : F) ∈ (ℂ⟮y', x'⟯).map L.val := by rw [hmap]; exact t.2
    rw [IntermediateField.mem_map] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have : s = t := Subtype.ext hst
    rwa [← this]
  have hy' : y' ^ 2 = aeval x' octPoly := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, x', y']
    rw [hy]
    exact Polynomial.aeval_algHom_apply L.val x' octPoly
  obtain ⟨-, -, hexL, hgL⟩ := model_facts hx' hgen' hy'
  have hFL : IsFunctionField ℂ L := isFunctionField_of_model hx' hgen' hy'
  have hfinx : FiniteDimensional ℂ⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hle : ℂ⟮x⟯ ≤ L := by
    rw [hL, adjoin_simple_le_iff]; exact hxL
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ⟮x⟯ L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℂ⟮x⟯ L F
  have h := hurwitz_genus_formula (k := ℂ) (k' := ℂ) (F := L) (F' := F) hFL hF hexL hex
  rw [hgL, hg, Module.finrank_self] at h
  have hd := Divisor.degree_different_nonneg ℂ F hFL
  have hpos : 0 < Module.finrank L F := Module.finrank_pos
  have h1 : Module.finrank L F = 1 := by
    push_cast at h
    nlinarith
  exact IntermediateField.eq_of_le_of_finrank_eq' (le_top : L ≤ ⊤) (by rw [h1]; simp)

/-- **A genus-three function field containing `y² = x⁷ + 69x⁴ + 1008x` (with `x`
transcendental) has at most twelve automorphisms.** -/
theorem card_algEquiv_le_twelve_of_model (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hg : genus ℂ F = 3) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x octPoly) : Nat.card (F ≃ₐ[ℂ] F) ≤ 12 :=
  card_algEquiv_le_twelve hF hex (by omega) hx
    (finrank_adjoin_eq_two hx (adjoin_eq_top_of_model hF hex hg hx hy) hy) hy

end

end Paper60.L21

#print axioms Paper60.L21.card_algEquiv_le_twelve_of_model
