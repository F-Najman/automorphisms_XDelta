import Paper60.X13ModelWork.DegreeAndGeneration.Result
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Automorphism
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.RatFunc.Mobius
import Paper60.Level63LiftComparison

/-! # Stage `AutomorphismBound` (parent P12)

Let `K` be an algebraically closed field of characteristic zero and let `F ⊇ K(X)` be a field with
`F = K(X)(y)` and `y² = f₁₃(X)`, where `f₁₃ = x⁶ - 2x⁵ + x⁴ - 2x³ + 6x² - 4x + 1`
(`IsF13Model`). Then:

* `F / K` has genus two and exact constants (TauCeti, `genus_eq_of_sq_eq`).
* Every `K`-automorphism `σ` of `F` maps `K(x)` onto itself (TauCeti, Stichtenoth 6.2.4). So
  `σ x = (a x + b)/(c x + d)` with `ad - bc ≠ 0`, and `σ y = v · y` with `v ∈ K(x)`.
* The Möbius map `(a b; c d)` preserves the six branch points (`IsF13Model.exists_gl`).
* **Kernel.** The automorphisms acting trivially on the branch line (`σ x = x`) are exactly
  `1` and the hyperelliptic involution `ι : y ↦ -y` (`IsF13Model.kernel`).
* **Bound.** With the proved branch stabilizer order six (`X13BranchStabilizer.result`),
  `Aut(F / K)` is finite of order at most `12` (`IsF13Model.card_le`).

Transport to `X₁(13)`: by DegreeAndGeneration, `ℂ(X₁(13)) = ℂ(xMero)(yMero)` with
`yMero² = f₁₃(xMero)`, so `ℂ(X₁(13))` is such a model (`isF13Model_X13`). Hence the field of
meromorphic functions of the actual compact curve `Analytic.Curve (Gamma1 13)` has at most twelve
`ℂ`-automorphisms (`result`).
-/

namespace Paper60.X13ModelWork.AutomorphismBound

open Polynomial IntermediateField
open Paper60.IndependentWork.SmallX1Models (f13 f13Poly f13Poly_squarefree eval_f13Poly)
open Paper60.IndependentWork.X13BranchStabilizer (F13 F13_div branchPoints projStab mk2 zeroSet
  coe_mem_zeroSet det_ne_zero')
open scoped Pointwise

set_option linter.unusedSectionVars false

/-! ## 1. Polynomial identities -/

/-- `F₁₃(u, z)` over any commutative ring. -/
def H13 {R : Type*} [CommRing R] (u z : R) : R :=
  u ^ 6 - 2 * u ^ 5 * z + u ^ 4 * z ^ 2 - 2 * u ^ 3 * z ^ 3 + 6 * u ^ 2 * z ^ 4 - 4 * u * z ^ 5 +
    z ^ 6

theorem F13_eq_H13 {K : Type*} [Field K] (u z : K) : F13 u z = H13 u z := rfl

theorem map_H13 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u z : R) :
    φ (H13 u z) = H13 (φ u) (φ z) := by
  simp [H13, map_ofNat]

theorem map_f13 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : R) :
    φ (f13 u) = f13 (φ u) := by
  simp [f13, map_ofNat]

theorem algebraMap_f13Poly (K : Type*) [Field K] :
    algebraMap K[X] (RatFunc K) (f13Poly K) = f13 (RatFunc.X : RatFunc K) := by
  simp [f13Poly, f13, RatFunc.algebraMap_X, map_ofNat]

theorem f13Poly_ne_zero (K : Type*) [Field K] : f13Poly K ≠ 0 := by
  intro h
  have := SexticExtension.natDegree_f13Poly (K := K)
  rw [h, natDegree_zero] at this
  norm_num at this

/-- **Valuation at the roots of a squarefree polynomial.** If `G = h² f` in `K(X)` with `f`
squarefree, then `h` is a polynomial and `f ∣ G`. -/
theorem dvd_of_eq_sq_mul {K : Type*} [Field K] {G f : K[X]} (hf : Squarefree f) {h : RatFunc K}
    (H : algebraMap K[X] (RatFunc K) G = h ^ 2 * algebraMap K[X] (RatFunc K) f) : f ∣ G := by
  have hden : algebraMap K[X] (RatFunc K) h.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr h.denom_ne_zero
  have hpoly : G * h.denom ^ 2 = h.num ^ 2 * f := by
    apply RatFunc.algebraMap_injective K
    rw [← RatFunc.num_div_denom h] at H
    simp only [map_mul, map_pow]
    rw [H]
    field_simp
  have hcop : IsCoprime (h.denom ^ 2) (h.num ^ 2) := (RatFunc.isCoprime_num_denom h).symm.pow
  have hd : h.denom ^ 2 ∣ f := by
    have : h.denom ^ 2 ∣ f * h.num ^ 2 := ⟨G, by rw [mul_comm f, ← hpoly, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_right this
  have hu : IsUnit h.denom := hf _ (by rwa [sq] at hd)
  have : f ∣ G * h.denom ^ 2 := ⟨h.num ^ 2, by rw [hpoly, mul_comm]⟩
  exact (IsUnit.dvd_mul_right (hu.pow 2)).mp this

theorem lin_ne_zero {K : Type*} [Field K] {c d : K} (h : c ≠ 0 ∨ d ≠ 0) :
    (C c * X + C d : K[X]) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : K[X] => p.coeff 1) h0
  have h2 := congrArg (fun p : K[X] => p.coeff 0) h0
  simp at h1 h2
  tauto

/-- Two `K`-algebra maps out of `K(X)` agreeing on `X` are equal. -/
theorem ratFunc_algHom_ext {K L : Type*} [Field K] [Field L] [Algebra K L]
    {φ ψ : RatFunc K →ₐ[K] L} (h : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  ext
  exact h

/-! ## 2. Möbius maps of `ℙ¹(K)` -/

section Projective

variable {K : Type*} [Field K] [DecidableEq K]

theorem row_ne_zero (g : GL (Fin 2) K) : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_or, not_not] at h
  apply det_ne_zero' g
  simp [h.1, h.2]

theorem branchPoints_finite : (branchPoints K).Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot (f13Poly_ne_zero K)).image
    (fun r : K => (r : OnePoint K))).subset ?_
  rintro _ ⟨ρ, rfl, hρ⟩
  exact ⟨ρ, by simpa [Polynomial.IsRoot, eval_f13Poly] using hρ, rfl⟩

/-- If the substituted sextic `F₁₃(aρ + b, cρ + d)` vanishes at every root `ρ` of `f₁₃`, then
`(a b; c d)` preserves the six branch points. -/
theorem smul_branchPoints_of_root {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (hroot : ∀ ρ, f13 ρ = 0 → F13 (a * ρ + b) (c * ρ + d) = 0) :
    mk2 a b c d hdet • branchPoints K = branchPoints K := by
  have hsub : mk2 a b c d hdet • branchPoints K ⊆ branchPoints K := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Set.mem_smul_set.mp hq
    obtain ⟨ρ, rfl, hρ⟩ := hp
    have h0 := hroot ρ hρ
    rw [OnePoint.smul_some_eq_ite]
    change (if c * ρ + d = 0 then OnePoint.infty
      else (((a * ρ + b) / (c * ρ + d) : K) : OnePoint K)) ∈ _
    split_ifs with hcd
    · exfalso
      rw [hcd] at h0
      have hab : a * ρ + b = 0 := by simpa [F13] using h0
      apply hdet
      linear_combination a * hcd - c * hab
    · change _ ∈ zeroSet _
      rw [coe_mem_zeroSet]
      have := F13_div (a * ρ + b) (c * ρ + d) hcd
      rw [h0] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hcd)
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set]) branchPoints_finite

/-- Two invertible matrices inducing the same map of `ℙ¹(K)` give the same linear fractional
transformation of `K(X)`. -/
theorem mobiusOf_eq_of_smul_eq [Infinite K] (g g' : GL (Fin 2) K)
    (h : ∀ p : OnePoint K, g • p = g' • p) :
    RatFunc.mobiusOf (g 0 0) (g 0 1) (g 1 0) (g 1 1) =
      RatFunc.mobiusOf (g' 0 0) (g' 0 1) (g' 1 0) (g' 1 1) := by
  set P : K[X] := (C (g 0 0) * X + C (g 0 1)) * (C (g' 1 0) * X + C (g' 1 1)) -
    (C (g' 0 0) * X + C (g' 0 1)) * (C (g 1 0) * X + C (g 1 1)) with hPdef
  set Q : K[X] := (C (g 1 0) * X + C (g 1 1)) * (C (g' 1 0) * X + C (g' 1 1)) with hQdef
  have hQ : Q ≠ 0 := mul_ne_zero (lin_ne_zero (row_ne_zero g)) (lin_ne_zero (row_ne_zero g'))
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Polynomial.finite_setOfPred_isRoot hQ).infinite_compl
    intro ρ hρ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsRoot, hQdef, eval_mul, eval_add, eval_C,
      eval_X, mul_eq_zero, not_or] at hρ
    have hp := h ρ
    rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite] at hp
    simp only [hρ.1, hρ.2, ↓reduceIte, OnePoint.coe_eq_coe] at hp
    rw [div_eq_div_iff hρ.1 hρ.2] at hp
    simp only [Set.mem_ofPred_eq, IsRoot, hPdef, eval_sub, eval_mul, eval_add, eval_C, eval_X]
    linear_combination hp
  rw [RatFunc.mobiusOf_def, RatFunc.mobiusOf_def,
    div_eq_div_iff (RatFunc.mobiusOf_den_ne_zero (det_ne_zero' g))
      (RatFunc.mobiusOf_den_ne_zero (det_ne_zero' g'))]
  have := congrArg (algebraMap K[X] (RatFunc K)) hP
  simp only [hPdef, map_sub, map_mul, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    map_zero] at this
  linear_combination this

end Projective

/-! ## 3. The explicit genus-two function field `y² = f₁₃(x)` -/

section Model

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra (RatFunc K) F]
  [IsScalarTower K (RatFunc K) F]

variable (K F) in
/-- The embedding `K(X) → F` as a `K`-algebra map. -/
noncomputable def emb : RatFunc K →ₐ[K] F := IsScalarTower.toAlgHom K (RatFunc K) F

variable (K F) in
/-- The coordinate `x` of the branch line, the image of `X`. -/
noncomputable def xF : F := algebraMap (RatFunc K) F RatFunc.X

variable (K F) in
/-- **The model hypothesis**: `F = K(x)(y)` with `y² = f₁₃(x)`. -/
structure IsF13Model (y : F) : Prop where
  gen : (RatFunc K)⟮y⟯ = ⊤
  sq : y ^ 2 = algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) (f13Poly K))

@[simp] theorem emb_apply (r : RatFunc K) : emb K F r = algebraMap (RatFunc K) F r := rfl

theorem emb_injective : Function.Injective (emb K F) := (emb K F).toRingHom.injective

theorem emb_X : emb K F RatFunc.X = xF K F := rfl

theorem transcendental_xF : Transcendental K (xF K F) :=
  (transcendental_algebraMap_iff (R := K)
    (FaithfulSMul.algebraMap_injective (RatFunc K) F)).mpr RatFunc.transcendental_X

theorem fieldRange_emb : (emb K F).fieldRange = K⟮xF K F⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
    Set.image_singleton, emb_X]

theorem mem_adjoin_xF_iff (z : F) :
    z ∈ K⟮xF K F⟯ ↔ ∃ r, algebraMap (RatFunc K) F r = z := by
  rw [← fieldRange_emb, AlgHom.mem_fieldRange]
  rfl

theorem finrank_adjoin_xF (h : Module.finrank (RatFunc K) F = 2) :
    Module.finrank K⟮xF K F⟯ F = 2 := by
  rw [← h]
  let e : RatFunc K ≃ₐ[K] K⟮xF K F⟯ :=
    (AlgEquiv.ofInjectiveField (emb K F)).trans (IntermediateField.equivOfEq fieldRange_emb)
  refine (Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) ?_).symm
  ext r
  rfl

theorem squarefree_f13Poly [CharZero K] : Squarefree (f13Poly K) :=
  f13Poly_squarefree (by norm_num)

theorem natDegree_f13Poly_pos : 0 < (f13Poly K).natDegree := by
  rw [SexticExtension.natDegree_f13Poly]
  norm_num

theorem two_ne_zero_ratFunc [CharZero K] : (2 : RatFunc K) ≠ 0 := by
  have := (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at this

namespace IsF13Model

variable [CharZero K] {y : F} (hM : IsF13Model K F y)
include hM

theorem finrank : Module.finrank (RatFunc K) F = 2 :=
  TauCeti.finrank_ratFunc_eq_two_of_sq_eq squarefree_f13Poly natDegree_f13Poly_pos hM.gen hM.sq

/-- **The model has genus two.** -/
theorem genus : TauCeti.genus K F = 2 := by
  rw [TauCeti.genus_eq_of_sq_eq two_ne_zero squarefree_f13Poly natDegree_f13Poly_pos hM.gen hM.sq,
    SexticExtension.natDegree_f13Poly]

/-- **`K` is the exact constant field of the model.** -/
theorem exact : IsIntegrallyClosedIn K F :=
  TauCeti.isIntegrallyClosedIn_of_sq_eq two_ne_zero squarefree_f13Poly natDegree_f13Poly_pos
    hM.gen hM.sq

theorem finrank_adjoin : Module.finrank K⟮xF K F⟯ F = 2 := finrank_adjoin_xF hM.finrank

theorem isFunctionField : TauCeti.IsFunctionField K F :=
  ⟨xF K F, transcendental_xF, Module.finite_of_finrank_pos (by rw [hM.finrank_adjoin]; norm_num)⟩

theorem y_sq : y ^ 2 = f13 (xF K F) := by
  rw [hM.sq, algebraMap_f13Poly, map_f13]
  rfl

theorem y_notMem (r : RatFunc K) : algebraMap (RatFunc K) F r ≠ y := by
  intro hr
  have h1 : (RatFunc K)⟮y⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (hr ▸ IntermediateField.algebraMap_mem _ r)
  have h2 := hM.finrank
  rw [← IntermediateField.finrank_top', ← hM.gen, h1, IntermediateField.finrank_bot] at h2
  norm_num at h2

theorem y_notMem_adjoin : y ∉ K⟮xF K F⟯ := by
  intro h
  obtain ⟨r, hr⟩ := (mem_adjoin_xF_iff y).mp h
  exact hM.y_notMem r hr

/-- `1, y` are linearly independent over `K(x)`. -/
theorem eq_zero_of {u v : RatFunc K}
    (h : algebraMap (RatFunc K) F u + algebraMap (RatFunc K) F v * y = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, zero_mul, add_zero, map_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hv' : algebraMap (RatFunc K) F v ≠ 0 := (_root_.map_ne_zero _).mpr hv
    apply hM.y_notMem (-(u / v))
    have hy : y = -(algebraMap (RatFunc K) F u) / algebraMap (RatFunc K) F v := by
      rw [eq_div_iff hv']
      linear_combination h
    rw [hy, map_neg, map_div₀, neg_div]

/-- Every element of the model is `u + v y` with `u, v ∈ K(x)`. -/
theorem exists_repr (z : F) :
    ∃ u v : RatFunc K, z = algebraMap (RatFunc K) F u + algebraMap (RatFunc K) F v * y := by
  have : FiniteDimensional (RatFunc K) F :=
    Module.finite_of_finrank_pos (by rw [hM.finrank]; norm_num)
  have hint : IsIntegral (RatFunc K) y := IsIntegral.of_finite _ _
  let pb := IntermediateField.adjoin.powerBasis hint
  have htop := IntermediateField.finrank_top' (F := RatFunc K) (E := F)
  rw [← hM.gen] at htop
  have hdim : pb.dim = 2 := by rw [← pb.finrank, htop, hM.finrank]
  obtain ⟨p, hp, hz⟩ := pb.exists_eq_aeval ⟨z, hM.gen ▸ IntermediateField.mem_top⟩
  rw [hdim] at hp
  have hp' := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)
  refine ⟨p.coeff 0, p.coeff 1, ?_⟩
  have hz' : z = ((aeval pb.gen p : (RatFunc K)⟮y⟯) : F) := congrArg Subtype.val hz
  rw [hp'] at hz'
  rw [hz']
  simp only [map_add, map_mul, aeval_C, aeval_X, IntermediateField.coe_add,
    IntermediateField.coe_mul, pb, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.AdjoinSimple.coe_gen]
  rw [add_comm]
  rfl

/-! ### Automorphisms -/

/-- **Every automorphism preserves `K(x)`** (TauCeti, Stichtenoth Proposition 6.2.4, using
genus two). -/
theorem map_adjoin (σ : F ≃ₐ[K] F) : K⟮xF K F⟯.map (σ : F →ₐ[K] F) = K⟮xF K F⟯ :=
  TauCeti.map_adjoin_eq_self_of_finrank_adjoin_eq_two hM.isFunctionField hM.exact
    (by rw [hM.genus]) transcendental_xF hM.finrank_adjoin σ

theorem apply_mem_iff (σ : F ≃ₐ[K] F) (z : F) : σ z ∈ K⟮xF K F⟯ ↔ z ∈ K⟮xF K F⟯ := by
  constructor
  · intro h
    rw [← hM.map_adjoin σ] at h
    obtain ⟨w, hw, hwz⟩ := h
    rwa [← σ.injective hwz]
  · intro h
    rw [← hM.map_adjoin σ]
    exact ⟨z, h, rfl⟩

/-- **Every automorphism scales `y`**: `σ y = v · y` with `v ∈ K(x)`. -/
theorem exists_sigma_y (σ : F ≃ₐ[K] F) :
    ∃ v : RatFunc K, σ y = algebraMap (RatFunc K) F v * y := by
  obtain ⟨u, v, huv⟩ := hM.exists_repr (σ y)
  have hsq : σ y ^ 2 ∈ K⟮xF K F⟯ := by
    rw [← map_pow, hM.apply_mem_iff, hM.sq, mem_adjoin_xF_iff]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := (mem_adjoin_xF_iff _).mp hsq
  have e : algebraMap (RatFunc K) F
      (u ^ 2 + v ^ 2 * algebraMap K[X] (RatFunc K) (f13Poly K) - w) +
      algebraMap (RatFunc K) F (2 * u * v) * y = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hw, huv]
    linear_combination (-(algebraMap (RatFunc K) F v) ^ 2) * hM.sq
  obtain ⟨-, h2⟩ := hM.eq_zero_of e
  rcases mul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h two_ne_zero_ratFunc
    · exact ⟨v, by rw [huv, h, map_zero, zero_add]⟩
  · exfalso
    apply hM.y_notMem_adjoin
    rw [← hM.apply_mem_iff σ, huv, h, map_zero, zero_mul, add_zero, mem_adjoin_xF_iff]
    exact ⟨u, rfl⟩

/-- **Every automorphism is Möbius on the branch line**: `σ x = (a x + b)/(c x + d)`. -/
theorem exists_mobius (σ : F ≃ₐ[K] F) : ∃ a b c d : K, a * d - b * c ≠ 0 ∧
    σ (xF K F) = emb K F (RatFunc.mobiusOf a b c d) := by
  have hx : σ (xF K F) ∈ K⟮xF K F⟯ :=
    (hM.apply_mem_iff σ _).mpr (IntermediateField.mem_adjoin_simple_self K _)
  rw [← fieldRange_emb] at hx
  obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.mp hx
  have htop : K⟮r⟯ = ⊤ := by
    apply IntermediateField.map_injective (emb K F)
    rw [IntermediateField.adjoin_map, Set.image_singleton, hr, ← AlgHom.fieldRange_eq_map,
      fieldRange_emb]
    have := hM.map_adjoin σ
    rw [IntermediateField.adjoin_map, Set.image_singleton] at this
    exact this
  obtain ⟨a, b, c, d, hdet, hm⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  exact ⟨a, b, c, d, hdet, by rw [hm, hr]⟩

/-- The substituted sextic vanishes at the roots of `f₁₃`. -/
theorem root (σ : F ≃ₐ[K] F) {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (hσ : σ (xF K F) = emb K F (RatFunc.mobiusOf a b c d)) (ρ : K) (hρ : f13 ρ = 0) :
    F13 (a * ρ + b) (c * ρ + d) = 0 := by
  obtain ⟨v, hv⟩ := hM.exists_sigma_y σ
  have hσf : σ (f13 (xF K F)) = f13 (σ (xF K F)) := map_f13 (σ : F →+* F) _
  have h1 : f13 (σ (xF K F)) = algebraMap (RatFunc K) F v ^ 2 * f13 (xF K F) := by
    rw [← hσf, ← hM.y_sq, map_pow, hv]
    ring
  have h2 : f13 (RatFunc.mobiusOf a b c d) = v ^ 2 * f13 (RatFunc.X : RatFunc K) := by
    apply emb_injective (K := K) (F := F)
    have e1 : emb K F (f13 (RatFunc.mobiusOf a b c d)) = f13 (emb K F (RatFunc.mobiusOf a b c d)) :=
      map_f13 (emb K F : RatFunc K →+* F) _
    have e2 : emb K F (v ^ 2 * f13 RatFunc.X) = algebraMap (RatFunc K) F v ^ 2 * f13 (xF K F) := by
      rw [map_mul, map_pow, emb_apply,
        show emb K F (f13 RatFunc.X) = f13 (emb K F RatFunc.X) from
          map_f13 (emb K F : RatFunc K →+* F) _, emb_X]
    rw [e1, e2, ← hσ, h1]
  have hden := RatFunc.mobiusOf_den_ne_zero hdet
  have h3 : F13 (RatFunc.C a * RatFunc.X + RatFunc.C b) (RatFunc.C c * RatFunc.X + RatFunc.C d) =
      ((RatFunc.C c * RatFunc.X + RatFunc.C d) ^ 3 * v) ^ 2 * f13 (RatFunc.X : RatFunc K) := by
    rw [F13_div _ _ hden, ← RatFunc.mobiusOf_def, h2]
    ring
  have h4 : algebraMap K[X] (RatFunc K) (H13 (C a * X + C b) (C c * X + C d)) =
      ((RatFunc.C c * RatFunc.X + RatFunc.C d) ^ 3 * v) ^ 2 *
        algebraMap K[X] (RatFunc K) (f13Poly K) := by
    rw [algebraMap_f13Poly, ← h3, F13_eq_H13, map_H13]
    simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  obtain ⟨q, hq⟩ := dvd_of_eq_sq_mul squarefree_f13Poly h4
  have h5 := congrArg (Polynomial.eval ρ) hq
  rw [eval_mul, eval_f13Poly, hρ, zero_mul] at h5
  rw [F13_eq_H13, ← h5]
  simp [H13]

variable [DecidableEq K]

/-- **The action on the branch line lands in the branch stabilizer.** -/
theorem exists_gl (σ : F ≃ₐ[K] F) : ∃ g : GL (Fin 2) K, g • branchPoints K = branchPoints K ∧
    σ (xF K F) = emb K F (RatFunc.mobiusOf (g 0 0) (g 0 1) (g 1 0) (g 1 1)) := by
  obtain ⟨a, b, c, d, hdet, hσ⟩ := hM.exists_mobius σ
  exact ⟨mk2 a b c d hdet, smul_branchPoints_of_root hdet (hM.root σ hdet hσ), hσ⟩

/-- The induced Möbius map of `ℙ¹(K)`. -/
noncomputable def toProj (σ : F ≃ₐ[K] F) : OnePoint K → OnePoint K :=
  fun p => (hM.exists_gl σ).choose • p

theorem toProj_mem (σ : F ≃ₐ[K] F) : hM.toProj σ ∈ projStab K :=
  ⟨_, (hM.exists_gl σ).choose_spec.1, rfl⟩

theorem apply_x_eq_of_toProj_eq [Infinite K] {σ τ : F ≃ₐ[K] F} (h : hM.toProj σ = hM.toProj τ) :
    σ (xF K F) = τ (xF K F) := by
  rw [(hM.exists_gl σ).choose_spec.2, (hM.exists_gl τ).choose_spec.2,
    mobiusOf_eq_of_smul_eq _ _ (fun p => congrFun h p)]

omit [DecidableEq K] in
theorem apply_algebraMap_of_apply_x {σ : F ≃ₐ[K] F} (h : σ (xF K F) = xF K F) (r : RatFunc K) :
    σ (algebraMap (RatFunc K) F r) = algebraMap (RatFunc K) F r := by
  have : (σ : F →ₐ[K] F).comp (emb K F) = emb K F := ratFunc_algHom_ext h
  exact congrArg (fun φ : RatFunc K →ₐ[K] F => φ r) this

omit [DecidableEq K] in
theorem mem_fixing_iff (σ : F ≃ₐ[K] F) :
    σ ∈ K⟮xF K F⟯.fixingSubgroup ↔ σ (xF K F) = xF K F := by
  constructor
  · intro h
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h _
      (IntermediateField.mem_adjoin_simple_self K _)
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := (mem_adjoin_xF_iff z).mp hz
    exact hM.apply_algebraMap_of_apply_x h r

omit [DecidableEq K] in
theorem eq_one_of {σ : F ≃ₐ[K] F} (hx : σ (xF K F) = xF K F) (hy : σ y = y) : σ = 1 := by
  ext z
  obtain ⟨u, v, rfl⟩ := hM.exists_repr z
  rw [map_add, map_mul, hM.apply_algebraMap_of_apply_x hx, hM.apply_algebraMap_of_apply_x hx, hy]
  rfl

omit [DecidableEq K] in
theorem sigma_y_of_fix {σ : F ≃ₐ[K] F} (hx : σ (xF K F) = xF K F) : σ y = y ∨ σ y = -y := by
  have : σ y ^ 2 = y ^ 2 := by
    rw [← map_pow, hM.sq, hM.apply_algebraMap_of_apply_x hx]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp this

omit [DecidableEq K] in
theorem card_fixing : Nat.card K⟮xF K F⟯.fixingSubgroup = 2 := by
  have : FiniteDimensional K⟮xF K F⟯ F :=
    Module.finite_of_finrank_pos (by rw [hM.finrank_adjoin]; norm_num)
  have h2F : (2 : F) ≠ 0 := by
    have := (_root_.map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have h2E : (2 : K⟮xF K F⟯) ≠ 0 := fun h => h2F (by simpa using congrArg Subtype.val h)
  have : Algebra.IsSeparable K⟮xF K F⟯ F :=
    TauCeti.Algebra.isSeparable_of_finrank_eq_two h2E hM.finrank_adjoin
  exact natCard_fixingSubgroup_of_finrank_eq_two _ hM.finrank_adjoin

omit [DecidableEq K] in
/-- **The kernel of the action on the branch line**: the automorphisms fixing `x` are exactly the
identity and the hyperelliptic involution `ι : y ↦ -y`. -/
theorem kernel : ∃ ι : F ≃ₐ[K] F, ι (xF K F) = xF K F ∧ ι y = -y ∧ ι ≠ 1 ∧
    ∀ σ : F ≃ₐ[K] F, σ (xF K F) = xF K F ↔ σ = 1 ∨ σ = ι := by
  have hN := hM.card_fixing
  have : Finite K⟮xF K F⟯.fixingSubgroup := Nat.finite_of_card_ne_zero (by rw [hN]; norm_num)
  have : Nontrivial K⟮xF K F⟯.fixingSubgroup :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hN]; norm_num)
  obtain ⟨⟨ι, hι⟩, hne⟩ := exists_ne (1 : K⟮xF K F⟯.fixingSubgroup)
  have hne' : ι ≠ 1 := fun h => hne (Subtype.ext h)
  have hιx := (hM.mem_fixing_iff ι).mp hι
  have hιy : ι y = -y := by
    rcases hM.sigma_y_of_fix hιx with h | h
    · exact absurd (hM.eq_one_of hιx h) hne'
    · exact h
  refine ⟨ι, hιx, hιy, hne', fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · rcases hM.sigma_y_of_fix hσ with h | h
    · exact Or.inl (hM.eq_one_of hσ h)
    · right
      have h1 : (ι⁻¹ * σ) (xF K F) = xF K F := by
        show ι.symm (σ (xF K F)) = xF K F
        rw [hσ, AlgEquiv.symm_apply_eq, hιx]
      have h2 : (ι⁻¹ * σ) y = y := by
        show ι.symm (σ y) = y
        rw [h, AlgEquiv.symm_apply_eq, hιy]
      have := hM.eq_one_of h1 h2
      rw [inv_mul_eq_one] at this
      exact this.symm
  · rintro (rfl | rfl)
    · rfl
    · exact hιx

/-- **Upper bound twelve**: combining the branch stabilizer of order six with the kernel of order
two, `Aut(F / K)` is finite of order at most `12`. -/
theorem card_le [IsAlgClosed K] : Finite (F ≃ₐ[K] F) ∧ Nat.card (F ≃ₐ[K] F) ≤ 12 := by
  have : Infinite K := IsAlgClosed.instInfinite
  set N := K⟮xF K F⟯.fixingSubgroup
  have hN : Nat.card N = 2 := hM.card_fixing
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; norm_num)
  have hS : (projStab K).ncard = 6 := Paper60.IndependentWork.X13BranchStabilizer.result K
  have : Finite (projStab K) := (Set.finite_of_ncard_ne_zero (by rw [hS]; norm_num)).to_subtype
  let Φ := hM.toProj
  let pick : (OnePoint K → OnePoint K) → (F ≃ₐ[K] F) := Function.invFun Φ
  have hfib : ∀ σ, pick (Φ σ) (xF K F) = σ (xF K F) := fun σ =>
    hM.apply_x_eq_of_toProj_eq (Function.invFun_eq ⟨σ, rfl⟩)
  let ψ : (F ≃ₐ[K] F) → projStab K × N := fun σ =>
    (⟨Φ σ, hM.toProj_mem σ⟩, ⟨(pick (Φ σ))⁻¹ * σ, by
      rw [hM.mem_fixing_iff]
      show (pick (Φ σ)).symm (σ (xF K F)) = xF K F
      rw [← hfib σ]
      exact (pick (Φ σ)).symm_apply_apply _⟩)
  have hinj : Function.Injective ψ := by
    intro σ τ h
    have h1 : Φ σ = Φ τ := congrArg (fun q => (q.1 : OnePoint K → OnePoint K)) h
    have h2 : (pick (Φ σ))⁻¹ * σ = (pick (Φ τ))⁻¹ * τ := congrArg (fun q => (q.2 : F ≃ₐ[K] F)) h
    rw [h1] at h2
    exact mul_left_cancel h2
  refine ⟨Finite.of_injective ψ hinj, ?_⟩
  have := Nat.card_le_card_of_injective ψ hinj
  rwa [Nat.card_prod, Nat.card_coe_set_eq, hS, hN] at this

end IsF13Model

end Model

/-- **The automorphism bound for the explicit genus-two function field** `y² = f₁₃(x)` over an
algebraically closed field of characteristic zero. -/
theorem model_result (K F : Type*) [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] (y : F)
    (hM : IsF13Model K F y) :
    TauCeti.genus K F = 2 ∧
    (∀ σ : F ≃ₐ[K] F, ∃ g : GL (Fin 2) K, g • branchPoints K = branchPoints K ∧
      σ (xF K F) = emb K F (RatFunc.mobiusOf (g 0 0) (g 0 1) (g 1 0) (g 1 1))) ∧
    (∀ σ : F ≃ₐ[K] F, ∃ v : RatFunc K, σ y = algebraMap (RatFunc K) F v * y) ∧
    (∃ ι : F ≃ₐ[K] F, ι (xF K F) = xF K F ∧ ι y = -y ∧ ι ≠ 1 ∧
      ∀ σ : F ≃ₐ[K] F, σ (xF K F) = xF K F ↔ σ = 1 ∨ σ = ι) ∧
    Finite (F ≃ₐ[K] F) ∧ Nat.card (F ≃ₐ[K] F) ≤ 12 :=
  ⟨hM.genus, hM.exists_gl, hM.exists_sigma_y, hM.kernel, hM.card_le.1, hM.card_le.2⟩

/-! ## 4. Transport to the actual `X₁(13)` -/

section X13

open DegreeAndGeneration SexticExtension CompactDescent

attribute [local instance] ratFuncAlgebra

/-- The `ℂ(X)`-algebra structure `X ↦ xMero` is compatible with the constants. -/
theorem isScalarTower_X13 : IsScalarTower ℂ (RatFunc ℂ) FX13 :=
  IsScalarTower.of_algebraMap_eq fun c => (ratFuncToX13.commutes c).symm

attribute [local instance] isScalarTower_X13

theorem xF_X13 : xF ℂ FX13 = xMero := ratFuncToX13_X

/-- **`ℂ(X₁(13))` is the explicit genus-two model** (the identification proved in
DegreeAndGeneration and CompactDescent). -/
theorem isF13Model_X13 : IsF13Model ℂ FX13 yMero where
  gen := adjoin_yMero_eq_top
  sq := by
    rw [yMero_sq_eq_aeval]
    exact (ratFuncToX13_algebraMap _).symm

/-- The function-field statement on `ℂ(X₁(13))`. -/
theorem fieldAut_X13 :
    TauCeti.genus ℂ FX13 = 2 ∧
    (∀ σ : FX13 ≃ₐ[ℂ] FX13, ∃ g : GL (Fin 2) ℂ, g • branchPoints ℂ = branchPoints ℂ ∧
      σ xMero = ratFuncToX13 (RatFunc.mobiusOf (g 0 0) (g 0 1) (g 1 0) (g 1 1))) ∧
    (∃ ι : FX13 ≃ₐ[ℂ] FX13, ι xMero = xMero ∧ ι yMero = -yMero ∧ ι ≠ 1 ∧
      ∀ σ : FX13 ≃ₐ[ℂ] FX13, σ xMero = xMero ↔ σ = 1 ∨ σ = ι) ∧
    Finite (FX13 ≃ₐ[ℂ] FX13) ∧ Nat.card (FX13 ≃ₐ[ℂ] FX13) ≤ 12 := by
  classical
  obtain ⟨hg, hgl, -, hker, hfin, hcard⟩ := model_result ℂ FX13 yMero isF13Model_X13
  rw [xF_X13] at hgl hker
  exact ⟨hg, hgl, hker, hfin, hcard⟩

/-- Biholomorphisms of the actual compact `X₁(13)` correspond to `ℂ`-automorphisms of its
meromorphic function field (Paper 60's `MeromorphicComparison.comapEquiv`). -/
theorem card_aut_X13 :
    Nat.card (Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 13)) =
      Nat.card (FX13 ≃ₐ[ℂ] FX13) :=
  Nat.card_congr (Paper60.MeromorphicComparison.comapEquiv (X := X13) (Y := X13))

/-- **Endpoint.** For the actual compact modular curve `X₁(13) = Analytic.Curve (Gamma1 13)`,
with `FX13 = ℂ(X₁(13))` its field of meromorphic functions and `xMero, yMero` the descended modular
coordinates (`yMero² = f₁₃(xMero)`):

* `ℂ(X₁(13))` has genus two;
* every `ℂ`-automorphism acts on the branch line by a Möbius map preserving the six branch points;
* the kernel of that action is `{1, ι}` with `ι yMero = -yMero`;
* `Aut(ℂ(X₁(13)) / ℂ)` is finite of order at most `12`;
* the biholomorphism group `Analytic.Aut (Gamma1 13)` is finite of order at most `12`. -/
theorem result :
    TauCeti.genus ℂ FX13 = 2 ∧
    (∀ σ : FX13 ≃ₐ[ℂ] FX13, ∃ g : GL (Fin 2) ℂ, g • branchPoints ℂ = branchPoints ℂ ∧
      σ xMero = ratFuncToX13 (RatFunc.mobiusOf (g 0 0) (g 0 1) (g 1 0) (g 1 1))) ∧
    (∃ ι : FX13 ≃ₐ[ℂ] FX13, ι xMero = xMero ∧ ι yMero = -yMero ∧ ι ≠ 1 ∧
      ∀ σ : FX13 ≃ₐ[ℂ] FX13, σ xMero = xMero ↔ σ = 1 ∨ σ = ι) ∧
    Finite (FX13 ≃ₐ[ℂ] FX13) ∧ Nat.card (FX13 ≃ₐ[ℂ] FX13) ≤ 12 ∧
    Finite (Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 13)) ∧
    Nat.card (Paper60.Analytic.Aut (CongruenceSubgroup.Gamma1 13)) ≤ 12 := by
  obtain ⟨hg, hgl, hker, hfin, hcard⟩ := fieldAut_X13
  refine ⟨hg, hgl, hker, hfin, hcard, ?_, card_aut_X13 ▸ hcard⟩
  exact Finite.of_equiv _ (Paper60.MeromorphicComparison.comapEquiv (X := X13) (Y := X13)).symm

end X13

end Paper60.X13ModelWork.AutomorphismBound
