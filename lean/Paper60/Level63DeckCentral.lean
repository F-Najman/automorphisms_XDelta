import Paper60.Level63ExactOrder
import Paper60.Level63CurveAutomorphisms
import Paper60.Level63CanonicalDiamond
import Paper60.Level63LiftDescent

/-! Proposition 9.1: the nontrivial diamond operator is central in the automorphism group of
the exceptional intermediate curve of level 63. -/

namespace Paper60.Level63

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane TauCeti TauCeti.ModularForm
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups ModularForm Matrix

noncomputable section

namespace DeckCentral

/-- An explicit element of `Γ₀(63)` with lower-right entry `2`, which is not in `Δ₆₃`. -/
def diamondSL : SL(2, ℤ) := ⟨!![32, 1; 63, 2], by norm_num [Matrix.det_fin_two_of]⟩

theorem diamondSL_10 : diamondSL 1 0 = 63 := rfl
theorem diamondSL_11 : diamondSL 1 1 = 2 := rfl

theorem diamondSL_mem : diamondSL ∈ Gamma0 63 := by
  rw [Gamma0_mem, diamondSL_10]
  decide

private theorem eta_weight' :
    ∀ i : Fin 7, (∑ δ ∈ (63 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

private theorem eta_first_congruence' :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (63 : ℕ).divisors, (δ : ℤ) * etaExponent i δ := by
  decide +kernel

private theorem eta_second_congruence' :
    ∀ i : Fin 7, (24 : ℤ) ∣ ∑ δ ∈ (63 : ℕ).divisors, ((63 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

private theorem kroneckerSym_zpow_reduce' {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

/-- The transformation of an eta quotient under an element of `Γ₀(63)`, with the character
value evaluated through an integer computation. -/
theorem eta_slash_of (i : Fin 7) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 63) (s : ℤ)
    (hgcd : ∀ δ ∈ (63 : ℕ).divisors, (δ : ℤ).gcd (γ 1 1) = 1)
    (hprod : ∏ δ ∈ (63 : ℕ).divisors,
      kroneckerSym (δ : ℤ) (γ 1 1) ^ (etaExponent i δ % 2).toNat = s) :
    (etaCuspForm i : ℍ → ℂ) ∣[(2 : ℤ)] γ = (s : ℂ) • (etaCuspForm i : ℍ → ℂ) := by
  rw [coe_etaCuspForm, etaQuotient_slash_eq_smul (eta_weight' i) (eta_first_congruence' i)
    (eta_second_congruence' i) hγ]
  congr 1
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) hprod
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce' (hgcd δ hδ) (etaExponent i δ)

/-- The signs of the seven eta quotients under the diamond. -/
def etaSign : Fin 7 → ℤ := ![1, 1, 1, -1, -1, -1, -1]

private theorem eta_gcd_two : ∀ δ ∈ (63 : ℕ).divisors, (δ : ℤ).gcd 2 = 1 := by decide +kernel

private theorem eta_prod_two : ∀ i : Fin 7, ∏ δ ∈ (63 : ℕ).divisors,
    kroneckerSym (δ : ℤ) 2 ^ (etaExponent i δ % 2).toNat = etaSign i := by decide +kernel

theorem eta_slash_diamond (i : Fin 7) :
    (etaCuspForm i : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL = (etaSign i : ℂ) • (etaCuspForm i : ℍ → ℂ) :=
  eta_slash_of i diamondSL diamondSL_mem _ (by rw [diamondSL_11]; exact eta_gcd_two)
    (by rw [diamondSL_11]; exact eta_prod_two i)

theorem translateThird_coe (a : ℤ) (f : CuspForm etaLevel63 2) :
    (translateThird a f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((a : ℝ) / 3) := by
  simp only [translateThird, CuspForm.coe_restrict, CuspForm.coe_translate]

private theorem eta0_gcd : ∀ a : ZMod 3, ∀ δ ∈ (63 : ℕ).divisors,
    (δ : ℤ).gcd (2 - 21 * (a.val : ℤ)) = 1 := by decide +kernel

private theorem eta0_prod : ∀ a : ZMod 3, ∏ δ ∈ (63 : ℕ).divisors,
    kroneckerSym (δ : ℤ) (2 - 21 * (a.val : ℤ)) ^ (etaExponent 0 δ % 2).toNat = 1 := by
  decide +kernel

/-- Conjugation by a translation by thirds preserves the lower-right entry modulo 21, and the
first eta quotient is invariant under the resulting matrices. -/
theorem translate_eta0_slash (a : ZMod 3) :
    (translateThird (a.val : ℤ) (etaCuspForm 0) : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL =
      translateThird (a.val : ℤ) (etaCuspForm 0) := by
  have hsq : ((2 : ℤ) : ZMod 3) ^ 2 = 1 := by decide
  obtain ⟨γ', _, hC, hD, hmul⟩ :=
    exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom (M := 3) diamondSL
      (c := 7) (a := (a.val : ℤ)) (a' := (a.val : ℤ)) (by rw [diamondSL_10]; norm_num)
      (by rw [diamondSL_11, hsq, mul_one])
  change upperRightHom (((a.val : ℤ) : ℝ) / 3) * mapGL ℝ diamondSL =
    mapGL ℝ γ' * upperRightHom (((a.val : ℤ) : ℝ) / 3) at hmul
  have hγ' : γ' ∈ Gamma0 63 := by
    rw [Gamma0_mem, hC, diamondSL_10]
    decide
  have hd' : γ' 1 1 = 2 - 21 * (a.val : ℤ) := by
    rw [hD, diamondSL_11]
    push_cast
    ring
  rw [translateThird_coe]
  change ((etaCuspForm 0 : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom (((a.val : ℤ) : ℝ) / 3)) ∣[(2 : ℤ)]
    mapGL ℝ diamondSL = _
  rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul]
  change ((etaCuspForm 0 : ℍ → ℂ) ∣[(2 : ℤ)] γ') ∣[(2 : ℤ)] _ = _
  rw [eta_slash_of 0 γ' hγ' 1 (by rw [hd']; exact eta0_gcd a) (by rw [hd']; exact eta0_prod a),
    Int.cast_one, one_smul]

theorem residue_eta0_slash (j : ZMod 3) :
    (residueCuspForm j (etaCuspForm 0) : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL =
      residueCuspForm j (etaCuspForm 0) := by
  simp only [residueCuspForm, filterThird, FunLike.coe_smul, FunLike.coe_sum,
    ModularForm.SL_smul_slash, SlashAction.sum_slash, translate_eta0_slash]

/-- The signs of the nine candidate forms under the diamond. -/
def candSign : Fin 9 → ℤ := ![1, 1, 1, -1, -1, -1, -1, 1, 1]

private theorem candSign_eta : ∀ (k : Fin 9) (h : k.val < 7), candSign k = etaSign ⟨k.val, h⟩ := by
  decide

private theorem candSign_residue : ∀ k : Fin 9, ¬ k.val < 7 → candSign k = 1 := by decide

theorem candidate_slash (k : Fin 9) :
    (CanonicalQExpansion.candidate k : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL =
      (candSign k : ℂ) • (CanonicalQExpansion.candidate k : ℍ → ℂ) := by
  by_cases h : k.val < 7
  · have he : CanonicalQExpansion.candidate k = etaCuspForm ⟨k.val, h⟩ := by
      simp only [CanonicalQExpansion.candidate, h, ↓reduceDIte]
    rw [he, eta_slash_diamond, candSign_eta k h]
  · have he : CanonicalQExpansion.candidate k =
        residueCuspForm ((k.val - 7 : ℕ) : ZMod 3) (etaCuspForm 0) := by
      simp only [CanonicalQExpansion.candidate, h, ↓reduceDIte]
    rw [he, residue_eta0_slash, candSign_residue k h, Int.cast_one, one_smul]

theorem diamondSL_not_mem : diamondSL ∉ gammaDelta 63 delta63 := by
  intro h
  have hs := SlashInvariantFormClass.slash_action_eq (etaCuspForm 3) (mapGL ℝ diamondSL)
    (Subgroup.mem_map_of_mem _ h)
  change (etaCuspForm 3 : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL = _ at hs
  rw [eta_slash_diamond] at hs
  have hI := congrFun hs UpperHalfPlane.I
  have h3 : ((etaSign 3 : ℤ) : ℂ) = -1 := by norm_num [etaSign]
  rw [Pi.smul_apply, h3, smul_eq_mul] at hI
  exact etaCuspForm_ne_zero 3 UpperHalfPlane.I (by linear_combination (-1 / 2 : ℂ) * hI)

theorem diamondPSL_not_mem :
    sl2zToPSL2R diamondSL ∉ Analytic.projectiveGroup (gammaDelta 63 delta63) := by
  rintro ⟨h, hh, he⟩
  apply diamondSL_not_mem
  have hk : h⁻¹ * diamondSL ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [sl2zToPSL2R_ker] at hk
  have hc : Subgroup.center SL(2, ℤ) ≤ gammaDelta 63 delta63 := center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 63 delta63).mpr neg_one_mem_delta63)
  simpa using mul_mem hh (hc hk)

open Subgroup.CompactifiedQuotient in
theorem deck_apply_ofQuotient (τ : ℍ) :
    deck (ofQuotient (Quotient.mk _ τ)) = ofQuotient (Quotient.mk _ (diamondSL • τ)) := by
  rw [← diamond_eq_deck (g := sl2zToPSL2R diamondSL) (Subgroup.mem_map_of_mem _ diamondSL_mem)
    diamondPSL_not_mem]
  change ofQuotient (Quotient.mk _ (sl2zToPSL2R diamondSL • τ)) = _
  rw [UpperHalfPlane.sl2zToPSL2R_smul]

open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface MeromorphicFunction in
/-- The pullback by the deck involution of the ratio of a cusp form to the first eta quotient,
for a cusp form that is an eigenvector of the slash action of the diamond matrix. -/
theorem comap_deck_etaCuspRatio (F : CuspForm etaLevel63 2) (c : ℂ)
    (hF : (F : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL = c • (F : ℍ → ℂ)) :
    comapAlgEquiv deck (etaCuspRatio F) = algebraMap ℂ CoverField c * etaCuspRatio F := by
  apply MeromorphicFunction.ext
  refine congrFun ((comapAlgEquiv deck (etaCuspRatio F)).continuous.ext_on dense_range_ofQuotient
    (algebraMap ℂ CoverField c * etaCuspRatio F).continuous ?_)
  rintro _ ⟨p, rfl⟩
  induction p using Quotient.inductionOn with
  | _ τ =>
  rw [comapAlgEquiv_apply, deck_apply_ofQuotient, etaCuspRatio_apply_ofQuotient,
    mul_apply_of_eq_coe (congrFun (coe_algebraMap c) _) (etaCuspRatio_apply_ofQuotient F τ)]
  refine congrArg (fun z : ℂ => (z : OnePoint ℂ)) ?_
  have h1 := congrFun hF τ
  have h0 := congrFun (eta_slash_diamond 0) τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at h1 h0
  have hs0 : ((etaSign 0 : ℤ) : ℂ) = 1 := by norm_num [etaSign]
  rw [hs0, one_mul] at h0
  generalize denom _ τ ^ (-(2 : ℤ)) = u at h0 h1
  have hη := etaCuspForm_ne_zero 0 τ
  have hu : u ≠ 0 := by
    rintro rfl
    exact hη (by simpa using h0.symm)
  have hη' : etaCuspForm 0 (diamondSL • τ) ≠ 0 := etaCuspForm_ne_zero 0 _
  rw [← mul_div_mul_right _ _ hu, h1, h0]
  field_simp

open CanonicalQExpansion CanonicalOrbit TauCeti.RiemannSurface MeromorphicFunction

private theorem diamond_basis_integral : ∀ j k : Fin 9,
    ∑ i, diamondIntegral i j * basisNumerator i k = basisNumerator j k * candSign k := by
  decide +kernel

theorem ratioCoord_eq_sum (i : Fin 9) : ratioCoord i =
    (12 : ℂ)⁻¹ • ∑ k, (basisNumerator i k : ℂ) • etaCuspRatio (candidate k) := by
  change etaCuspRatioLinear (coordinate i) = _
  simp only [CanonicalQExpansion.coordinate, map_smul, map_sum, basisDenominator]
  norm_num
  rfl

theorem comap_deck_candidate (k : Fin 9) :
    comapAlgEquiv deck (etaCuspRatio (candidate k)) =
      (candSign k : ℂ) • etaCuspRatio (candidate k) := by
  rw [comap_deck_etaCuspRatio _ _ (candidate_slash k), Algebra.smul_def]

/-- The deck involution acts on the nine coordinate ratios by the row action of the integral
diamond matrix. -/
theorem comap_deck_ratioCoord (j : Fin 9) :
    comapAlgEquiv deck (ratioCoord j) =
      (ratioCoord ᵥ* diamondMatrix.map (algebraMap ℂ CoverField)) j := by
  let c : Fin 9 → CoverField := fun k ↦ etaCuspRatio (candidate k)
  have lhs : comapAlgEquiv deck (ratioCoord j) =
      ∑ k, ((12 : ℂ)⁻¹ * ((basisNumerator j k : ℂ) * candSign k)) • c k := by
    rw [ratioCoord_eq_sum j, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, comap_deck_candidate, smul_smul, smul_smul, mul_assoc]
  have rhs : (ratioCoord ᵥ* diamondMatrix.map (algebraMap ℂ CoverField)) j =
      ∑ k, (∑ i, (diamondIntegral i j : ℂ) * ((12 : ℂ)⁻¹ * basisNumerator i k)) • c k := by
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← Algebra.smul_def, ratioCoord_eq_sum i, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, mul_assoc]
    simp [diamondMatrix, c]
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have h := congrArg (Int.cast : ℤ → ℂ) (diamond_basis_integral j k)
  push_cast at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

section Commutation

variable {L : Type*} [Field L] [Algebra ℂ L]

theorem algHom_eq_of_adjoin_eq_top {s : Set L} (hs : IntermediateField.adjoin ℂ s = ⊤)
    (φ₁ φ₂ : L →ₐ[ℂ] L) (h : ∀ x ∈ s, φ₁ x = φ₂ x) : φ₁ = φ₂ := by
  have he := IntermediateField.adjoin_algHom_ext ℂ
    (φ₁ := φ₁.comp (IntermediateField.adjoin ℂ s).val)
    (φ₂ := φ₂.comp (IntermediateField.adjoin ℂ s).val) (fun x hx ↦ h x hx)
  ext y
  have hy : y ∈ IntermediateField.adjoin ℂ s := hs ▸ IntermediateField.mem_top
  exact congrArg (fun φ : IntermediateField.adjoin ℂ s →ₐ[ℂ] L ↦ φ ⟨y, hy⟩) he

theorem algEquiv_vecMul (σ : L ≃ₐ[ℂ] L) (v : Fin 9 → L) (A : Matrix (Fin 9) (Fin 9) ℂ)
    (j : Fin 9) :
    σ ((v ᵥ* A.map (algebraMap ℂ L)) j) = ((fun k ↦ σ (v k)) ᵥ* A.map (algebraMap ℂ L)) j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgEquiv.commutes]

omit [Algebra ℂ L] in
theorem ratio_smul_vecMul {c : L} (hc : c ≠ 0) (v : Fin 9 → L) (A : Matrix (Fin 9) (Fin 9) L)
    (j s : Fin 9) : ((c • v) ᵥ* A) j / ((c • v) ᵥ* A) s = (v ᵥ* A) j / (v ᵥ* A) s := by
  rw [Matrix.smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hc]

end Commutation

theorem comap_mul (u v : CoverAut) (f : CoverField) :
    comapAlgEquiv (u * v) f = comapAlgEquiv v (comapAlgEquiv u f) := by
  apply MeromorphicFunction.ext
  intro x
  rfl

/-- Each of the 96 explicit automorphisms commutes with the deck involution, because the word
matrices commute with the diamond matrix. -/
theorem word_commutes_deck (i : Fin 96) : Commute (distinctCurveAutomorphisms i) deck := by
  let e := distinctCurveAutomorphisms
  have hspec := (exists_distinctCurveAutomorphisms 0).choose_spec i
  have he : ∀ j, comapAlgEquiv (e i) (ratioCoord j / ratioCoord 0) =
      wordVector i ratioCoord j / wordVector i ratioCoord 0 := by
    intro j
    have h := hspec (MvPolynomial.X j)
    simp only [MvPolynomial.aeval_X, projectiveRatios] at h
    exact h
  have hr0 : ratioCoord 0 ≠ 0 := ratio_ne_zero 0
  have hw0 : wordVector i ratioCoord 0 ≠ 0 := by
    intro h
    have h1 := he 0
    rw [div_self hr0, map_one, h, div_zero] at h1
    exact one_ne_zero h1
  have hwv : wordVector i ratioCoord =
      ratioCoord ᵥ* (wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField) := rfl
  have hd : (fun k ↦ comapAlgEquiv deck (ratioCoord k)) =
      ratioCoord ᵥ* diamondMatrix.map (algebraMap ℂ CoverField) := funext comap_deck_ratioCoord
  have hcomm : (wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField) *
      diamondMatrix.map (algebraMap ℂ CoverField) =
      diamondMatrix.map (algebraMap ℂ CoverField) *
        (wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, (diamondMatrix_commutes_word i).eq]
  have hy : (fun k ↦ comapAlgEquiv (e i) (((ratioCoord 0)⁻¹ • ratioCoord) k)) =
      (wordVector i ratioCoord 0)⁻¹ • wordVector i ratioCoord := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, he k, Pi.smul_apply, smul_eq_mul,
      inv_mul_eq_div]
  apply MeromorphicComparison.comapEquiv.injective
  apply AlgEquiv.coe_toAlgHom_injective
  apply algHom_eq_of_adjoin_eq_top (projectiveField_eq_top 0)
  rintro _ ⟨j, rfl⟩
  change comapAlgEquiv (e i * deck) (ratioCoord j / ratioCoord 0) =
    comapAlgEquiv (deck * e i) (ratioCoord j / ratioCoord 0)
  rw [comap_mul, comap_mul]
  have lhs : comapAlgEquiv deck (comapAlgEquiv (e i) (ratioCoord j / ratioCoord 0)) =
      (ratioCoord ᵥ* (diamondMatrix.map (algebraMap ℂ CoverField) *
        (wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField))) j /
      (ratioCoord ᵥ* (diamondMatrix.map (algebraMap ℂ CoverField) *
        (wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField))) 0 := by
    rw [he j, map_div₀, hwv, algEquiv_vecMul, algEquiv_vecMul, hd, Matrix.vecMul_vecMul]
  have rhs : comapAlgEquiv (e i) (comapAlgEquiv deck (ratioCoord j / ratioCoord 0)) =
      (ratioCoord ᵥ* ((wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField) *
        diamondMatrix.map (algebraMap ℂ CoverField))) j /
      (ratioCoord ᵥ* ((wordUnit i : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField) *
        diamondMatrix.map (algebraMap ℂ CoverField))) 0 := by
    rw [map_div₀ (comapAlgEquiv deck), comap_deck_ratioCoord, comap_deck_ratioCoord,
      ← ratio_smul_vecMul (inv_ne_zero hr0) ratioCoord _ j 0, map_div₀, algEquiv_vecMul,
      algEquiv_vecMul, hy, ratio_smul_vecMul (inv_ne_zero hw0), hwv, Matrix.vecMul_vecMul]
  rw [lhs, rhs, hcomm]

/-- Since the curve has exactly 96 automorphisms, every automorphism is one of the 96 words,
each of which commutes with the deck involution. -/
theorem deck_central' (u : CoverAut) : Commute u deck := by
  have hfin : Finite CoverAut := Nat.finite_of_card_ne_zero (by rw [card_coverAut_eq_96]; decide)
  have hbij := distinctCurveAutomorphisms.injective.bijective_of_nat_card_le
    (by rw [card_coverAut_eq_96, Nat.card_eq_fintype_card, Fintype.card_fin])
  obtain ⟨i, rfl⟩ := hbij.2 u
  exact word_commutes_deck i

end DeckCentral

/-- **Proposition 9.1 (δ central).** The nontrivial diamond operator is central in the
automorphism group of the exceptional intermediate curve of level 63. -/
theorem deck_central (u : CoverAut) : Commute u deck := DeckCentral.deck_central' u

end

end Paper60.Level63
