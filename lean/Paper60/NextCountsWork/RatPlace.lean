import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Map
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Places of a rational function field

In `ℂ(X)` the only place where `X - B` has positive order is `(X - B)`, with order one; the only
place where `X` has negative order is `∞`, with order `-1`.  Transported along any
`ℂ`-isomorphism `RatFunc ℂ ≃ₐ[ℂ] E`. -/

namespace Paper60.NextCounts

open TauCeti Polynomial

theorem X_sub_algebraMap (B : ℂ) :
    (RatFunc.X - algebraMap ℂ (RatFunc ℂ) B : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (X - C B) := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem ratFunc_place_zero (P : Place ℂ (RatFunc ℂ)) (B : ℂ)
    (h : 0 < P.ord (RatFunc.X - algebraMap ℂ (RatFunc ℂ) B)) :
    P.ord (RatFunc.X - algebraMap ℂ (RatFunc ℂ) B) = 1 ∧
      P = Place.adicOfIrreducible (irreducible_X_sub_C B) := by
  classical
  rw [X_sub_algebraMap] at h ⊢
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · exfalso
    rw [Place.ord_infty, RatFunc.intDegree_polynomial, natDegree_X_sub_C] at h
    norm_num at h
  · rw [Place.ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C B)] at h ⊢
    split_ifs at h ⊢ with hassoc
    · exact ⟨rfl, (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq _).mpr hassoc⟩
    · exact absurd h (lt_irrefl 0)

theorem ratFunc_place_pole (P : Place ℂ (RatFunc ℂ)) (h : P.ord (RatFunc.X : RatFunc ℂ) < 0) :
    P.ord (RatFunc.X : RatFunc ℂ) = -1 ∧ P = Place.infty ℂ := by
  classical
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · rw [Place.ord_infty, RatFunc.intDegree_X]
    exact ⟨rfl, rfl⟩
  · exfalso
    rw [Place.ord_adicOfIrreducible_X hq] at h
    split_ifs at h <;> omega

variable {E : Type*} [Field E] [Algebra ℂ E]

/-- In `E ≅ ℂ(X)`, a place where `X - B` has positive order: order one, and the place is unique. -/
theorem place_zero (e : RatFunc ℂ ≃ₐ[ℂ] E) (Q : Place ℂ E) (B : ℂ)
    (h : 0 < Q.ord (e RatFunc.X - algebraMap ℂ E B)) :
    Q.ord (e RatFunc.X - algebraMap ℂ E B) = 1 ∧
      Q = (Place.adicOfIrreducible (irreducible_X_sub_C B)).map e := by
  have he : e RatFunc.X - algebraMap ℂ E B = e (RatFunc.X - algebraMap ℂ (RatFunc ℂ) B) := by
    rw [map_sub, AlgEquiv.commutes]
  have hord : ∀ z, Q.ord (e z) = (Q.map e.symm).ord z := fun z ↦ by
    rw [Place.ord_map, AlgEquiv.symm_symm]
  rw [he, hord] at h ⊢
  obtain ⟨h1, h2⟩ := ratFunc_place_zero _ B h
  refine ⟨h1, ?_⟩
  rw [← h2, Place.map_map_symm]

/-- In `E ≅ ℂ(X)`, a place where `X` has negative order: order `-1`, and the place is unique. -/
theorem place_pole (e : RatFunc ℂ ≃ₐ[ℂ] E) (Q : Place ℂ E) (h : Q.ord (e RatFunc.X) < 0) :
    Q.ord (e RatFunc.X) = -1 ∧ Q = (Place.infty ℂ).map e := by
  have hord : ∀ z, Q.ord (e z) = (Q.map e.symm).ord z := fun z ↦ by
    rw [Place.ord_map, AlgEquiv.symm_symm]
  rw [hord] at h ⊢
  obtain ⟨h1, h2⟩ := ratFunc_place_pole _ h
  refine ⟨h1, ?_⟩
  rw [← h2, Place.map_map_symm]

end Paper60.NextCounts

#print axioms Paper60.NextCounts.place_zero
#print axioms Paper60.NextCounts.place_pole
