import Paper60.NextCountsWork.StabOrder
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-! # Orders of polynomials in a generator of a rational fixed field

With `F^G = ℂ(φ)` as in `StabOrder.lean`, and `P` a place of `F`:

* `ord_aeval_adic`: if `P` lies over `φ = w`, then `ord_P r(φ) = #Stab_G(P) · mult_w(r)`;
* `ord_aeval_infty`: if `P` lies over `φ = ∞`, then `ord_P r(φ) = -#Stab_G(P) · deg r`;
* `exists_poly`: an element of `F^G` whose poles are all poles of `φ` is a polynomial in `φ`.
-/

namespace Paper60.Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction IntermediateField Polynomial
open scoped IntermediateField

section

variable (G : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) [Finite G]
variable {φ : CoverField} (hφ : Transcendental ℂ φ) (hE : fixedField G = ℂ⟮φ⟯)

theorem algebraMap_ratFunc_eq_aeval (r : ℂ[X]) :
    algebraMap ℂ[X] (RatFunc ℂ) r = aeval (RatFunc.X : RatFunc ℂ) r := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem aeval_eq_algebraMap_ratEquiv (r : ℂ[X]) :
    aeval φ r = algebraMap (fixedField G) CoverField
      (ratEquiv G hφ hE (algebraMap ℂ[X] (RatFunc ℂ) r)) := by
  rw [algebraMap_ratFunc_eq_aeval, ← aeval_algHom_apply, ← aeval_algebraMap_apply,
    IntermediateField.algebraMap_apply, coe_ratEquiv_X]

/-- Order of `r(φ)` at a place over `φ = w`. -/
theorem ord_aeval_adic (P : Place ℂ CoverField) (w : ℂ)
    (hP : P.restrict ℂ (fixedField G) =
      (Place.adicOfIrreducible (irreducible_X_sub_C w)).map (ratEquiv G hφ hE))
    (r : ℂ[X]) (hr : r ≠ 0) :
    P.ord (aeval φ r) =
      Nat.card {g : G // P.map (g : CoverField ≃ₐ[ℂ] CoverField) = P} * rootMultiplicity w r := by
  classical
  rw [aeval_eq_algebraMap_ratEquiv G hφ hE, Place.ord_algebraMap_restrict ℂ (fixedField G) P, hP,
    Place.ord_map_apply, Place.ord_adicOfIrreducible_algebraMap, card_fix_eq_ramificationIdx,
    rootMultiplicity_eq_multiplicity, if_neg hr]

/-- Order of `r(φ)` at a place over `φ = ∞`. -/
theorem ord_aeval_infty (P : Place ℂ CoverField)
    (hP : P.restrict ℂ (fixedField G) = (Place.infty ℂ).map (ratEquiv G hφ hE)) (r : ℂ[X]) :
    P.ord (aeval φ r) =
      -(Nat.card {g : G // P.map (g : CoverField ≃ₐ[ℂ] CoverField) = P} * r.natDegree : ℤ) := by
  rw [aeval_eq_algebraMap_ratEquiv G hφ hE, Place.ord_algebraMap_restrict ℂ (fixedField G) P, hP,
    Place.ord_map_apply, Place.ord_infty, RatFunc.intDegree_polynomial, card_fix_eq_ramificationIdx]
  ring

omit [Finite G] in
theorem adic_map_ne_infty_map {E : Type*} [Field E] [Algebra ℂ E] (e : RatFunc ℂ ≃ₐ[ℂ] E)
    (a : ℂ) : (Place.adicOfIrreducible (irreducible_X_sub_C a)).map e ≠ (Place.infty ℂ).map e := by
  classical
  intro h
  have h1 := Place.ord_map_apply (P := Place.adicOfIrreducible (irreducible_X_sub_C a)) (e := e)
    RatFunc.X
  have h2 := Place.ord_map_apply (P := Place.infty ℂ) (e := e) RatFunc.X
  rw [h, h2, Place.ord_infty, RatFunc.intDegree_X, Place.ord_adicOfIrreducible_X] at h1
  split_ifs at h1

omit [Finite G] in
/-- A root of the denominator is a pole. -/
theorem ord_adic_neg_of_denom_root (Ψ : RatFunc ℂ) (a : ℂ) (ha : Ψ.denom.IsRoot a) :
    (Place.adicOfIrreducible (irreducible_X_sub_C a)).ord Ψ < 0 := by
  classical
  have hnum : ¬ Ψ.num.IsRoot a := by
    intro hn
    have hc := RatFunc.isCoprime_num_denom Ψ
    have h1 : (X - C a) ∣ Ψ.num := dvd_iff_isRoot.mpr hn
    have h2 : (X - C a) ∣ Ψ.denom := dvd_iff_isRoot.mpr ha
    exact not_isUnit_X_sub_C a (hc.isUnit_of_dvd' h1 h2)
  have hnum0 : Ψ.num ≠ 0 := fun h ↦ hnum (by simp [h])
  have hden0 : Ψ.denom ≠ 0 := Ψ.denom_ne_zero
  have hn' : algebraMap ℂ[X] (RatFunc ℂ) Ψ.num ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hnum0
  have hd' : algebraMap ℂ[X] (RatFunc ℂ) Ψ.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hden0
  have key := Place.ord_div (P := Place.adicOfIrreducible (irreducible_X_sub_C a)) hn' hd'
  rw [RatFunc.num_div_denom, Place.ord_adicOfIrreducible_algebraMap,
    Place.ord_adicOfIrreducible_algebraMap] at key
  rw [key]
  have h0 : multiplicity (X - C a) Ψ.num = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h ↦ hnum (dvd_iff_isRoot.mp h))
  have h1 : 0 < multiplicity (X - C a) Ψ.denom :=
    multiplicity_pos_of_dvd (dvd_iff_isRoot.mpr ha) (finiteMultiplicity_X_sub_C a hden0)
  rw [h0]
  push_cast
  omega

include hφ hE in
/-- **An element of `F^G` with poles only at poles of `φ` is a polynomial in `φ`.** -/
theorem exists_poly (ψ : CoverField) (hψ : ψ ∈ fixedField G)
    (hpole : ∀ P : Place ℂ CoverField, P.ord ψ < 0 → P.ord φ < 0) :
    ∃ p : ℂ[X], ψ = aeval φ p := by
  classical
  set e := ratEquiv G hφ hE
  obtain ⟨Ψ, hΨ⟩ := e.surjective ⟨ψ, hψ⟩
  have hψe : ψ = algebraMap (fixedField G) CoverField (e Ψ) := by rw [hΨ]; rfl
  -- the denominator has no roots
  have hroot : ∀ a : ℂ, ¬ Ψ.denom.IsRoot a := by
    intro a ha
    set Q : Place ℂ (fixedField G) := (Place.adicOfIrreducible (irreducible_X_sub_C a)).map e
    obtain ⟨P, hP⟩ := Place.restrict_surjective (k := ℂ) (F := fixedField G)
      (MeromorphicFunction.isFunctionField (X := CoverCurve)) Q
    have hP' : P.restrict ℂ (fixedField G) = Q := hP
    have hordΨ := ord_adic_neg_of_denom_root Ψ a ha
    have hordP : P.ord ψ < 0 := by
      rw [hψe, Place.ord_algebraMap_restrict ℂ (fixedField G) P, hP', Place.ord_map_apply]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast Place.ramificationIdx_pos _ P) hordΨ
    obtain ⟨-, hinf⟩ := ord_eq_neg_card G hφ hE P (hpole P hordP)
    exact adic_map_ne_infty_map e a (hP'.symm.trans hinf)
  have hden : Ψ.denom = 1 := by
    have hdeg : Ψ.denom.natDegree = 0 := by
      by_contra h
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Ψ.denom (by
        rw [degree_eq_natDegree Ψ.denom_ne_zero]; exact_mod_cast h)
      exact hroot a ha
    exact Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom Ψ) hdeg
  have hΨ' : Ψ = algebraMap ℂ[X] (RatFunc ℂ) Ψ.num := by
    have h := RatFunc.num_div_denom Ψ
    rw [hden, map_one, div_one] at h
    exact h.symm
  refine ⟨Ψ.num, ?_⟩
  rw [hψe, aeval_eq_algebraMap_ratEquiv G hφ hE, ← hΨ']

end

end Paper60.Level37

#print axioms Paper60.Level37.ord_aeval_adic
#print axioms Paper60.Level37.ord_aeval_infty
#print axioms Paper60.Level37.exists_poly
