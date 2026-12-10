import Paper60.Exceptional37Work.BaseUpper

/-! # Field-level upper bound: a function field with the model `y² = f(x)` has at most four
automorphisms -/

namespace Paper60.Base37.Upper

open Polynomial IntermediateField TauCeti
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

theorem aeval_mem_adjoin (x : F) (g : ℂ[X]) : aeval x g ∈ ℂ⟮x⟯ :=
  IntermediateField.algebra_adjoin_le_adjoin ℂ {x} (Polynomial.aeval_mem_adjoin_singleton ℂ x)

/-- **`σ x` is a linear fractional transformation of `x`.** -/
theorem exists_mobius (hF : IsFunctionField ℂ F) (hex : IsIntegrallyClosedIn ℂ F)
    (hg : 2 ≤ genus ℂ F) {x : F} (hx : Transcendental ℂ x)
    (hdeg : Module.finrank ℂ⟮x⟯ F = 2) (σ : F ≃ₐ[ℂ] F) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      σ x * (algebraMap ℂ F c * x + algebraMap ℂ F d) =
        algebraMap ℂ F a * x + algebraMap ℂ F b := by
  set τ := restrictAdjoinHom hF hex hg hx hdeg σ with hτ
  set e := RatFunc.algEquivOfTranscendental x hx with he
  set ψ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ := (e.trans τ).trans e.symm with hψ
  obtain ⟨a, b, c, d, hdet, hm⟩ :=
    RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top (RatFunc.adjoin_apply_X_eq_top ψ)
  refine ⟨a, b, c, d, hdet, ?_⟩
  have hD := RatFunc.mobiusOf_den_ne_zero hdet
  have h1 := RatFunc.mobiusOf_mul_den (a := a) (b := b) hD
  rw [hm] at h1
  have h2 := congrArg (fun r => ((e r : ℂ⟮x⟯) : F)) h1
  simp only [map_mul, map_add, IntermediateField.coe_mul, IntermediateField.coe_add] at h2
  have heX : ((e RatFunc.X : ℂ⟮x⟯) : F) = x := RatFunc.algEquivOfTranscendental_X x hx
  have hψX : ((e (ψ RatFunc.X) : ℂ⟮x⟯) : F) = σ x := by
    rw [hψ]
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    rw [hτ, coe_restrictAdjoinHom_apply, heX]
  have hC : ∀ r : ℂ, ((e (RatFunc.C r) : ℂ⟮x⟯) : F) = algebraMap ℂ F r := by
    intro r
    rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    rfl
  rw [hψX, hC, hC, hC, hC, heX] at h2
  exact h2

/-- `y` is not a rational function of `x`. -/
theorem not_mem_adjoin {x y : F} (hx : Transcendental ℂ x) (hy : y ^ 2 = aeval x sexticPoly) :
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
  have hpoly : r.num ^ 2 = r.denom ^ 2 * sexticPoly := by
    have : aeval x (r.num ^ 2 - r.denom ^ 2 * sexticPoly) = 0 := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination hy
    exact sub_eq_zero.mp ((transcendental_iff.mp hx) _ this)
  have hcop := RatFunc.isCoprime_num_denom r
  have hdvd : r.denom ^ 2 ∣ r.num ^ 2 := ⟨sexticPoly, hpoly⟩
  have hDu : IsUnit (r.denom ^ 2) := (IsCoprime.pow hcop).symm.isUnit_of_dvd' dvd_rfl hdvd
  obtain ⟨d0, hd0, hDd⟩ := Polynomial.isUnit_iff.mp hDu
  have hd0' : d0 ≠ 0 := hd0.ne_zero
  have hf : sexticPoly = C d0⁻¹ * r.num * r.num := by
    rw [mul_assoc, ← sq, hpoly, ← hDd, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd0', C_1, one_mul]
  have hNu : IsUnit r.num := squarefree_sexticPoly r.num ⟨C d0⁻¹, by rw [hf]; ring⟩
  obtain ⟨n0, -, hNn⟩ := Polynomial.isUnit_iff.mp hNu
  have := natDegree_sexticPoly
  rw [hf, ← hNn, ← C_mul, ← C_mul, natDegree_C] at this
  norm_num at this

/-- Every element of `F` is `p + q y` with `p, q ∈ ℂ(x)`. -/
theorem exists_decomp {x y : F} (hx : Transcendental ℂ x) (hdeg : Module.finrank ℂ⟮x⟯ F = 2)
    (hy : y ^ 2 = aeval x sexticPoly) (w : F) :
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

variable (hF : IsFunctionField ℂ F) (hex : IsIntegrallyClosedIn ℂ F) (hg : 2 ≤ genus ℂ F)
  {x y : F} (hx : Transcendental ℂ x) (hdeg : Module.finrank ℂ⟮x⟯ F = 2)
  (hy : y ^ 2 = aeval x sexticPoly)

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
/-- **Every automorphism sends `x` to `±x`.** -/
theorem sigma_x (σ : F ≃ₐ[ℂ] F) : σ x = x ∨ σ x = -x := by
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
    have : aeval x sexticPoly = 0 := by rw [← hy]; ring
    exact sexticPoly_ne_zero ((transcendental_iff.mp hx) _ this)
  set w := Q ^ 3 * σ y with hwdef
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) ((map_ne_zero σ).mpr hy0)
  have hσx : σ x = P / Q := by rw [eq_div_iff hQ]; exact hσ
  have hwsq : w ^ 2 = aeval x (Gpoly a b c d) := by
    have hσy : (σ y) ^ 2 = aeval (σ x) sexticPoly := by
      rw [← map_pow, hy, aeval_algHom_apply]
    rw [hwdef, mul_pow, hσy, hσx]
    simp only [sexticPoly, Gpoly, map_add, map_sub, map_neg, map_mul, map_pow, aeval_C, aeval_X]
    rw [← hP, ← hQdef]
    simp only [Algebra.algebraMap_eq_smul_one]
    field_simp
  have h2F : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℂ F)).mpr (two_ne_zero (α := ℂ))
    rwa [map_ofNat] at this
  obtain ⟨p, q, hpq⟩ := exists_decomp hx hdeg hy w
  have hyK := not_mem_adjoin hx hy
  have hGK : aeval x (Gpoly a b c d) ∈ ℂ⟮x⟯ := aeval_mem_adjoin x _
  have hfK : aeval x sexticPoly ∈ ℂ⟮x⟯ := aeval_mem_adjoin x _
  have hpq0 : (p : F) * (q : F) = 0 := by
    by_contra hne
    apply hyK
    have : y = (aeval x (Gpoly a b c d) - (p : F) ^ 2 - (q : F) ^ 2 * aeval x sexticPoly) /
        (2 * ((p : F) * q)) := by
      rw [eq_div_iff (mul_ne_zero h2F hne), ← hwsq, hpq, ← hy]
      ring
    rw [this]
    exact div_mem (sub_mem (sub_mem hGK (pow_mem p.2 2)) (mul_mem (pow_mem q.2 2) hfK))
      (mul_mem (ofNat_mem _ 2) (mul_mem p.2 q.2))
  rcases mul_eq_zero.mp hpq0 with hp | hq
  · rw [hp, zero_add] at hpq
    have hGq : aeval x (Gpoly a b c d) = (q : F) ^ 2 * aeval x sexticPoly := by
      rw [← hwsq, hpq, mul_pow, hy]
    set e := RatFunc.algEquivOfTranscendental x hx
    obtain ⟨r, hr⟩ := e.surjective q
    have hqr : (q : F) = aeval x r.num / aeval x r.denom := by
      rw [← hr]; exact RatFunc.algEquivOfTranscendental_apply x hx r
    have hD : aeval x r.denom ≠ 0 := by
      intro h0
      exact r.denom_ne_zero ((transcendental_iff.mp hx) _ h0)
    have hpoly : Gpoly a b c d * r.denom ^ 2 = r.num ^ 2 * sexticPoly := by
      have : aeval x (Gpoly a b c d * r.denom ^ 2 - r.num ^ 2 * sexticPoly) = 0 := by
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
    have hid : ∀ w : ℂ, Stab.Fh (a * w + b) (c * w + d) = lam * Stab.sextic w := by
      intro w
      rw [← eval_Gpoly, hlam, eval_mul, eval_C, eval_sexticPoly]
    obtain ⟨hb, hc, had⟩ := Stab.stabilizer a b c d lam hdet hid
    have hd : d ≠ 0 := by rintro rfl; apply hdet; rw [hc]; ring
    have hd' : algebraMap ℂ F d ≠ 0 := by simpa using hd
    have hσ' : σ x * algebraMap ℂ F d = algebraMap ℂ F a * x := by
      have := hσ
      rw [hQdef, hP, hb, hc] at this
      simpa using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp had with h | h
    · left
      apply mul_right_cancel₀ hd'
      rw [hσ', h, mul_comm]
    · right
      apply mul_right_cancel₀ hd'
      rw [hσ', h, map_neg]
      ring
  · exfalso
    rw [hq, zero_mul, add_zero] at hpq
    apply hyK
    rw [← preserves hF hex hg hx hdeg σ]
    have hσy : σ y = (p : F) / Q ^ 3 := by
      rw [eq_div_iff (pow_ne_zero _ hQ), ← hpq, hwdef]; ring
    rw [hσy]
    exact div_mem p.2 (pow_mem (by rw [hQa]; exact aeval_mem_adjoin x _) 3)

include hF hex hg hx hdeg hy in
/-- **A function field with the model `y² = -x⁶ - 9x⁴ - 11x² + 37` (and `[F : ℂ(x)] = 2`) has at
most four automorphisms.** -/
theorem card_algEquiv_le_four : Nat.card (F ≃ₐ[ℂ] F) ≤ 4 := by
  have : FiniteDimensional ℂ⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  set φ := restrictAdjoinHom hF hex hg hx hdeg with hφ
  have hker : Nat.card φ.ker = 2 := by
    rw [hφ, ker_restrictAdjoinHom]
    exact IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two _ hdeg
  have hrange : Nat.card φ.range ≤ 2 := by
    classical
    let g : φ.range → {t : F // t ∈ ({x, -x} : Finset F)} := fun τ =>
      ⟨((τ : ℂ⟮x⟯ ≃ₐ[ℂ] ℂ⟮x⟯) (AdjoinSimple.gen ℂ x) : F), by
        obtain ⟨σ, hσ⟩ := τ.2
        rw [← hσ, hφ, coe_restrictAdjoinHom_apply, AdjoinSimple.coe_gen]
        simpa using sigma_x hF hex hg hx hdeg hy σ⟩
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
    have hcard : Nat.card {t : F // t ∈ ({x, -x} : Finset F)} ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.card_le_two
    exact (Nat.card_le_card_of_injective g hg).trans hcard
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker] at h
  rw [h]
  omega

end

end Paper60.Base37.Upper

#print axioms Paper60.Base37.Upper.sigma_x
#print axioms Paper60.Base37.Upper.card_algEquiv_le_four
