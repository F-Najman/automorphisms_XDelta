import Paper60.NextCountsWork.SubgroupS
import Paper60.NextCountsWork.Final120
import Paper60.Exceptional37Work.CoverOrder

/-! # `#Aut(X_Δ₃₇(37))`: the order-120 case reduced to one group-theoretic input

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `Level37.exists_subgroupS` (`SubgroupS.lean`): the stabilizer `S` of `x̃ = x ∘ π` (MSD model
  `y² = -x⁶ - 9x⁴ - 11x² + 37` of `X₀(37)`) has order six, contains the deck group, and has
  fixed field exactly `ℂ(x̃)`.
* `Level37.no_index_four_overgroup` (`Bridge.lean`): no subgroup `K ⊇ S` of order `24` has
  (orbit) a place `P₀` with trivial `S`-stabilizer and `K P₀ = S P₀`, and (fibre) a `K`-translate
  with trivial `S`-stabilizer of every place with nontrivial `S`-stabilizer.  The coset product
  is a quartic in `1/(x̃ - x̃(P₀))` whose fibres give the pencil identity refuted in
  `PencilObstruction.lean`.
* `card_delta37_aut_of_overgroup`: hence `#Aut = 12`, given `Overgroup120`.

**Missing** (`Overgroup120`): if `#Aut = 120`, such a `K` exists for the `S` above.  In the
hypothetical case `Aut ≅ S₅` (Bring's curve, signature `(0; 2, 4, 5)`) one takes
`S = Sym{0,1,2}` (the only order-six subgroup containing a Sylow `3`-subgroup with rational
quotient), `K = Sym{0,1,2,3}`, `P₀` a point with stabilizer `⟨(0123)⟩`; a point with nontrivial
`S`-stabilizer has stabilizer `⟨(01)⟩` (say), and `k = (13)` moves it off the `S`-ramification.
What is not formalized is the identification `Aut ≅ S₅` (with `S ↦ Sym{0,1,2}` and the
stabilizer types) from `#Aut = 120`.
-/

namespace Paper60

open Level37 TauCeti TauCeti.RiemannSurface IntermediateField Polynomial
open scoped IntermediateField

/-- **The missing input**: in the hypothetical order-120 case, the order-six subgroup `S` with
rational fixed field `ℂ(x)` (MSD model `y² = f(x)`) and containing the deck group has an
index-four overgroup with the orbit and fibre properties. -/
def Overgroup120 : Prop :=
  Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 120 →
  ∀ (S : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) (x y : CoverField), Nat.card S = 6 →
    Transcendental ℂ x → fixedField S = ℂ⟮x⟯ → y ^ 2 = aeval x Base37.Upper.sexticPoly →
    (∀ d : CoverField ≃ₐ[BaseField] CoverField, d.restrictScalars ℂ ∈ S) →
    ∃ K : Subgroup (CoverField ≃ₐ[ℂ] CoverField), S ≤ K ∧ Nat.card K = 24 ∧
      (∃ P₀ : Place ℂ CoverField,
        (∀ s : S, P₀.map (s : CoverField ≃ₐ[ℂ] CoverField) = P₀ → s = 1) ∧
        ∀ k : K, ∃ s : S, P₀.map (k : CoverField ≃ₐ[ℂ] CoverField) =
          P₀.map (s : CoverField ≃ₐ[ℂ] CoverField)) ∧
      ∀ P : Place ℂ CoverField,
        (∃ s : S, s ≠ 1 ∧ P.map (s : CoverField ≃ₐ[ℂ] CoverField) = P) →
        ∃ k : K, ∀ s : S, (P.map (k : CoverField ≃ₐ[ℂ] CoverField)).map
          (s : CoverField ≃ₐ[ℂ] CoverField) = P.map (k : CoverField ≃ₐ[ℂ] CoverField) → s = 1

namespace Level37

theorem map_inv_eq_of_map_eq {P : Place ℂ CoverField} {g : CoverField ≃ₐ[ℂ] CoverField}
    (h : P.map g = P) : P.map g⁻¹ = P := by
  conv_lhs => rw [← h]
  rw [← place_map_mul, inv_mul_cancel]
  exact Place.map_refl P

/-- **Orbit counting.** If `P₀` has trivial `S`-stabilizer and `K`-stabilizer of order four, and
`[K : S] = 4`, then `K P₀ = S P₀`. -/
theorem orbit_eq_of_card_stab {S K : Subgroup (CoverField ≃ₐ[ℂ] CoverField)} [Finite K]
    (hSK : S ≤ K) (hS : Nat.card S = 6) (hK : Nat.card K = 24) (P₀ : Place ℂ CoverField)
    (htriv : ∀ s : S, P₀.map (s : CoverField ≃ₐ[ℂ] CoverField) = P₀ → s = 1)
    (h4 : Nat.card {k : K // P₀.map (k : CoverField ≃ₐ[ℂ] CoverField) = P₀} = 4) :
    ∀ k : K, ∃ s : S, P₀.map (k : CoverField ≃ₐ[ℂ] CoverField) =
      P₀.map (s : CoverField ≃ₐ[ℂ] CoverField) := by
  classical
  let T := {k : K // P₀.map (k : CoverField ≃ₐ[ℂ] CoverField) = P₀}
  let ψ : S × T → K := fun p ↦ (⟨p.1, hSK p.1.2⟩ : K) * p.2.1
  have hinj : Function.Injective ψ := by
    rintro ⟨s, h⟩ ⟨s', h'⟩ heq
    have heq' : (s : CoverField ≃ₐ[ℂ] CoverField) * ((h.1 : K) : CoverField ≃ₐ[ℂ] CoverField) =
        (s' : CoverField ≃ₐ[ℂ] CoverField) * ((h'.1 : K) : CoverField ≃ₐ[ℂ] CoverField) :=
      congrArg (fun z : K ↦ (z : CoverField ≃ₐ[ℂ] CoverField)) heq
    have hss : s'⁻¹ * s = 1 := by
      apply htriv
      have e : ((s'⁻¹ * s : S) : CoverField ≃ₐ[ℂ] CoverField) =
          ((h'.1 : K) : CoverField ≃ₐ[ℂ] CoverField) *
            ((h.1 : K) : CoverField ≃ₐ[ℂ] CoverField)⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        calc (s' : CoverField ≃ₐ[ℂ] CoverField)⁻¹ * s
            = (s' : CoverField ≃ₐ[ℂ] CoverField)⁻¹ *
                ((s : CoverField ≃ₐ[ℂ] CoverField) * ((h.1 : K) : CoverField ≃ₐ[ℂ] CoverField)) *
                ((h.1 : K) : CoverField ≃ₐ[ℂ] CoverField)⁻¹ := by group
          _ = _ := by rw [heq']; group
      rw [e, place_map_mul, map_inv_eq_of_map_eq h.2, h'.2]
    have hs : s = s' := (inv_mul_eq_one.mp hss).symm
    subst hs
    have hh : h = h' := Subtype.ext (mul_left_cancel heq)
    rw [hh]
  have hcard : Nat.card K ≤ Nat.card (S × T) := by
    rw [Nat.card_prod, hS, h4, hK]
  have hbij := hinj.bijective_of_nat_card_le hcard
  intro k
  obtain ⟨⟨s, h⟩, hk⟩ := hbij.2 k
  refine ⟨s, ?_⟩
  rw [← hk]
  change P₀.map ((s : CoverField ≃ₐ[ℂ] CoverField) * ((h.1 : K) : CoverField ≃ₐ[ℂ] CoverField)) = _
  rw [place_map_mul, h.2]

end Level37

/-- **The missing input, stabilizer form**: in the hypothetical order-120 case, the subgroup `S`
has an overgroup `K` of order `24` containing the stabilizer (of order four) of a place with
trivial `S`-stabilizer, and moving every `S`-ramified place off the `S`-ramification. -/
def Overgroup120Stab : Prop :=
  Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 120 →
  ∀ (S : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) (x y : CoverField), Nat.card S = 6 →
    Transcendental ℂ x → fixedField S = ℂ⟮x⟯ → y ^ 2 = aeval x Base37.Upper.sexticPoly →
    (∀ d : CoverField ≃ₐ[BaseField] CoverField, d.restrictScalars ℂ ∈ S) →
    ∃ K : Subgroup (CoverField ≃ₐ[ℂ] CoverField), S ≤ K ∧ Nat.card K = 24 ∧
      (∃ P₀ : Place ℂ CoverField,
        (∀ s : S, P₀.map (s : CoverField ≃ₐ[ℂ] CoverField) = P₀ → s = 1) ∧
        Nat.card {k : K // P₀.map (k : CoverField ≃ₐ[ℂ] CoverField) = P₀} = 4) ∧
      ∀ P : Place ℂ CoverField,
        (∃ s : S, s ≠ 1 ∧ P.map (s : CoverField ≃ₐ[ℂ] CoverField) = P) →
        ∃ k : K, ∀ s : S, (P.map (k : CoverField ≃ₐ[ℂ] CoverField)).map
          (s : CoverField ≃ₐ[ℂ] CoverField) = P.map (k : CoverField ≃ₐ[ℂ] CoverField) → s = 1

theorem overgroup120_of_stab (h : Overgroup120Stab) : Overgroup120 := by
  intro h120 S x y hS hx hE hy hdeck
  haveI : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ autField.symm.injective
  obtain ⟨K, hSK, hK, ⟨P₀, htriv, h4⟩, hW⟩ := h h120 S x y hS hx hE hy hdeck
  exact ⟨K, hSK, hK, ⟨P₀, htriv, orbit_eq_of_card_stab hSK hS hK P₀ htriv h4⟩, hW⟩

/-- `Overgroup120` excludes the order-120 case. -/
theorem card_ne_120_of_overgroup (h : Overgroup120) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120 := by
  intro h120
  haveI : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ autField.symm.injective
  obtain ⟨S, x, y, hS, hx, hE, hy, hdeck⟩ := exists_subgroupS
  obtain ⟨K, hSK, hK, ⟨P₀, htriv, horbit⟩, hW⟩ := h h120 S x y hS hx hE hy hdeck
  exact no_index_four_overgroup hSK hS hK hx hE hy P₀ htriv horbit hW

/-- **Conditional count**: `#Aut(X_Δ₃₇(37)) = 12`, given `Overgroup120`. -/
theorem card_delta37_aut_of_overgroup (h : Overgroup120) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 :=
  card_delta37_aut_of_ne_120 (card_ne_120_of_overgroup h)

/-- **Conditional count**, stabilizer form of the missing input. -/
theorem card_delta37_aut_of_overgroupStab (h : Overgroup120Stab) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 :=
  card_delta37_aut_of_overgroup (overgroup120_of_stab h)

/-- **The order-120 input, proved** (`Final120.lean`): `#Aut = 120` forces `Aut ≅ S₅`
(`GeoS5.autEquivS5`), `S ↦ Sym{0,1,2}`, and `K = Stab(3)` has the required properties. -/
theorem overgroup120Stab : Overgroup120Stab := by
  intro h120 S x _ hS _ hE _ hdeck
  exact Level37.Geo.overgroup120_main h120 S x hS hE hdeck

/-- **`#Aut(X_Δ₃₇(37)) = 12`.** -/
theorem card_delta37_aut : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 :=
  card_delta37_aut_of_overgroupStab overgroup120Stab

end Paper60

#print axioms Paper60.Level37.exists_subgroupS
#print axioms Paper60.Level37.no_index_four_overgroup
#print axioms Paper60.card_ne_120_of_overgroup
#print axioms Paper60.card_delta37_aut_of_overgroup
#print axioms Paper60.Level37.orbit_eq_of_card_stab
#print axioms Paper60.card_delta37_aut_of_overgroupStab
#print axioms Paper60.overgroup120Stab
#print axioms Paper60.card_delta37_aut
