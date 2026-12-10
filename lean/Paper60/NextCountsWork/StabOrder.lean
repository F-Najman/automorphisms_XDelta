import Paper60.Exceptional37Work.CoverLefschetz
import Paper60.NextCountsWork.RatPlace

/-! # Orders of a generator of a rational fixed field

Let `G` be a finite group of automorphisms of the function field `F` of `X_Δ₃₇(37)` whose fixed
field is `ℂ(φ)`, `φ` transcendental.  For a place `P` of `F`:

* `ord_sub_eq_card`: if `φ - B` vanishes at `P`, its order is `#Stab_G(P)`, and `P` lies over the
  place `φ = B` of `ℂ(φ)`;
* `ord_eq_neg_card`: if `φ` has a pole at `P`, its order is `-#Stab_G(P)`, and `P` lies over the
  place `φ = ∞`;
* `exists_conj_of_restrict_eq`: places with the same restriction to `ℂ(φ)` are `G`-conjugate.
-/

namespace Paper60.Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction IntermediateField
open scoped IntermediateField

section

variable (G : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) [Finite G]
variable {φ : CoverField} (hφ : Transcendental ℂ φ) (hE : fixedField G = ℂ⟮φ⟯)

/-- The rational parametrization `ℂ(X) ≃ ℂ(φ) = F^G`, `X ↦ φ`. -/
noncomputable def ratEquiv : RatFunc ℂ ≃ₐ[ℂ] fixedField G :=
  (RatFunc.algEquivOfTranscendental φ hφ).trans (IntermediateField.equivOfEq hE.symm)

theorem coe_ratEquiv_X : ((ratEquiv G hφ hE RatFunc.X : fixedField G) : CoverField) = φ := by
  simp [ratEquiv]

theorem algebraMap_ratEquiv_sub (B : ℂ) :
    algebraMap (fixedField G) CoverField
        (ratEquiv G hφ hE RatFunc.X - algebraMap ℂ (fixedField G) B) =
      φ - algebraMap ℂ CoverField B := by
  rw [map_sub, IsScalarTower.algebraMap_apply ℂ (fixedField G) CoverField B]
  congr 1
  exact coe_ratEquiv_X G hφ hE

/-- **Order at a zero of `φ - B`** is the stabilizer order. -/
theorem ord_sub_eq_card (P : Place ℂ CoverField) (B : ℂ)
    (h : 0 < P.ord (φ - algebraMap ℂ CoverField B)) :
    P.ord (φ - algebraMap ℂ CoverField B) =
        Nat.card {g : G // P.map (g : CoverField ≃ₐ[ℂ] CoverField) = P} ∧
      P.restrict ℂ (fixedField G) =
        (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C B)).map (ratEquiv G hφ hE) := by
  set e := ratEquiv G hφ hE
  have hres := Place.ord_algebraMap_restrict ℂ (fixedField G) P
    (e RatFunc.X - algebraMap ℂ (fixedField G) B)
  rw [algebraMap_ratEquiv_sub G hφ hE B] at hres
  have hcard := card_fix_eq_ramificationIdx G P
  have hpos : 0 < (P.restrict ℂ (fixedField G)).ord
      (e RatFunc.X - algebraMap ℂ (fixedField G) B) := by
    rw [hres] at h
    exact pos_of_mul_pos_right h (by positivity)
  obtain ⟨h1, h2⟩ := NextCounts.place_zero e _ B hpos
  refine ⟨?_, h2⟩
  rw [hres, h1, mul_one, hcard]

/-- **Order at a pole of `φ`** is minus the stabilizer order. -/
theorem ord_eq_neg_card (P : Place ℂ CoverField) (h : P.ord φ < 0) :
    P.ord φ = -(Nat.card {g : G // P.map (g : CoverField ≃ₐ[ℂ] CoverField) = P} : ℤ) ∧
      P.restrict ℂ (fixedField G) = (Place.infty ℂ).map (ratEquiv G hφ hE) := by
  set e := ratEquiv G hφ hE
  have hres := Place.ord_algebraMap_restrict ℂ (fixedField G) P (e RatFunc.X)
  have hX : algebraMap (fixedField G) CoverField (e RatFunc.X) = φ := coe_ratEquiv_X G hφ hE
  rw [hX] at hres
  have hcard := card_fix_eq_ramificationIdx G P
  have hneg : (P.restrict ℂ (fixedField G)).ord (e RatFunc.X) < 0 := by
    rw [hres] at h
    exact neg_of_mul_neg_right h (by positivity)
  obtain ⟨h1, h2⟩ := NextCounts.place_pole e _ hneg
  refine ⟨?_, h2⟩
  rw [hres, h1, hcard]
  ring

/-- Places with the same restriction to `F^G` are `G`-conjugate. -/
theorem exists_conj_of_restrict_eq {P Q : Place ℂ CoverField}
    (h : P.restrict ℂ (fixedField G) = Q.restrict ℂ (fixedField G)) :
    ∃ g : G, Q = P.map (g : CoverField ≃ₐ[ℂ] CoverField) := by
  obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq h
  refine ⟨galEquiv G σ, ?_⟩
  rw [coe_galEquiv, ← Place.smul_eq_map, hσ]

end

end Paper60.Level37

#print axioms Paper60.Level37.ord_sub_eq_card
#print axioms Paper60.Level37.ord_eq_neg_card
#print axioms Paper60.Level37.exists_conj_of_restrict_eq
