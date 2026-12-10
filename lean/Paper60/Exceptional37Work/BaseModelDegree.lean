import Paper60.Exceptional37Work.BaseUpperField
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-! # The model `y² = f(x)` generates a genus-two function field

If `F / ℂ` is a function field of genus two and `x, y ∈ F` satisfy `y² = f(x)` with `x`
transcendental and `f = -X⁶ - 9X⁴ - 11X² + 37`, then `F = ℂ(x, y)` and `[F : ℂ(x)] = 2`.
The subfield `L = ℂ(y, x)` has genus `⌊(6-1)/2⌋ = 2` (Tau Ceti), so the Hurwitz formula
`2 = [F : L] · 2 + deg Diff(F/L)` forces `[F : L] = 1`. -/

namespace Paper60.Base37.Upper

open Polynomial IntermediateField TauCeti
open scoped IntermediateField

noncomputable section

section Model

variable {E : Type*} [Field E] [Algebra ℂ E]

theorem algebraMap_ratFunc_sexticPoly {x : E} (hx : Transcendental ℂ x) (p : ℂ[X]) :
    letI := ratFuncAlgebraOfTranscendental hx
    algebraMap (RatFunc ℂ) E (algebraMap ℂ[X] (RatFunc ℂ) p) = aeval x p := by
  letI := ratFuncAlgebraOfTranscendental hx
  haveI := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let φ : ℂ[X] →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (RatFunc ℂ) E).comp
    (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ))
  have hφ : φ = aeval x := by
    apply Polynomial.algHom_ext
    simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', RatFunc.algebraMap_X,
      aeval_X]
    exact algebraMap_ratFuncAlgebraOfTranscendental_X hx
  exact congrArg (fun ψ : ℂ[X] →ₐ[ℂ] E => ψ p) hφ

variable {x y : E} (hx : Transcendental ℂ x) (hgen : ℂ⟮y, x⟯ = ⊤)
  (hy : y ^ 2 = aeval x sexticPoly)

include hgen hy in
theorem model_facts :
    letI := ratFuncAlgebraOfTranscendental hx
    FiniteDimensional (RatFunc ℂ) E ∧ Module.finrank (RatFunc ℂ) E = 2 ∧
      IsIntegrallyClosedIn ℂ E ∧ genus ℂ E = 2 := by
  letI := ratFuncAlgebraOfTranscendental hx
  haveI := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have hgen' : (RatFunc ℂ)⟮y⟯ = ⊤ := adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hx hgen
  have hy' : y ^ 2 = algebraMap (RatFunc ℂ) E (algebraMap ℂ[X] (RatFunc ℂ) sexticPoly) := by
    rw [algebraMap_ratFunc_sexticPoly hx]; exact hy
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hdeg : 0 < sexticPoly.natDegree := by rw [natDegree_sexticPoly]; norm_num
  obtain ⟨hfin, hsep⟩ :=
    finiteDimensional_and_isSeparable_of_sq_eq h2 squarefree_sexticPoly hdeg hgen' hy'
  refine ⟨hfin, finrank_ratFunc_eq_two_of_sq_eq squarefree_sexticPoly hdeg hgen' hy',
    isIntegrallyClosedIn_of_sq_eq h2 squarefree_sexticPoly hdeg hgen' hy', ?_⟩
  rw [genus_eq_of_sq_eq h2 squarefree_sexticPoly hdeg hgen' hy', natDegree_sexticPoly]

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

section Hurwitz

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- **In a genus-two function field, `y² = f(x)` generates everything.** -/
theorem adjoin_eq_top_of_model (hF : IsFunctionField ℂ F) (hex : IsIntegrallyClosedIn ℂ F)
    (hg : genus ℂ F = 2) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x sexticPoly) : ℂ⟮y, x⟯ = ⊤ := by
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
  have hy' : y' ^ 2 = aeval x' sexticPoly := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, x', y']
    rw [hy]
    exact Polynomial.aeval_algHom_apply L.val x' sexticPoly
  obtain ⟨-, -, hexL, hgL⟩ := model_facts hx' hgen' hy'
  have hFL : IsFunctionField ℂ L := isFunctionField_of_model hx' hgen' hy'
  -- `F / L` is finite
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
    omega
  have := IntermediateField.eq_of_le_of_finrank_eq' (le_top : L ≤ ⊤)
    (by rw [h1]; simp)
  exact this

/-- **The degree hypothesis is automatic.** -/
theorem finrank_adjoin_eq_two_of_model (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hg : genus ℂ F = 2) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x sexticPoly) : Module.finrank ℂ⟮x⟯ F = 2 :=
  finrank_adjoin_eq_two hx (adjoin_eq_top_of_model hF hex hg hx hy) hy

/-- **A genus-two function field containing `y² = -x⁶ - 9x⁴ - 11x² + 37` (with `x`
transcendental) has at most four automorphisms.** -/
theorem card_algEquiv_le_four_of_model (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hg : genus ℂ F = 2) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x sexticPoly) : Nat.card (F ≃ₐ[ℂ] F) ≤ 4 :=
  card_algEquiv_le_four hF hex hg.ge hx (finrank_adjoin_eq_two_of_model hF hex hg hx hy) hy

end Hurwitz

end

end Paper60.Base37.Upper

#print axioms Paper60.Base37.Upper.adjoin_eq_top_of_model
#print axioms Paper60.Base37.Upper.card_algEquiv_le_four_of_model
