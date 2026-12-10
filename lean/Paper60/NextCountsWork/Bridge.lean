import Paper60.NextCountsWork.Fiber
import Paper60.NextCountsWork.PencilFiber

/-! # From an index-four overgroup to the refuted pencil

Let `S ≤ K` be groups of automorphisms of `F = ℂ(X_Δ₃₇(37))` with `#S = 6`, `#K = 24`,
`F^S = ℂ(x)`, and `y ∈ F` with `y² = f(x)`, `f = -x⁶ - 9x⁴ - 11x² + 37`.  If

* (orbit) some place `P₀` has trivial `S`-stabilizer and `K P₀ = S P₀`, and
* (fibre) every place with nontrivial `S`-stabilizer has a `K`-translate with trivial
  `S`-stabilizer,

then the coset product is a quartic `p(t)`, `t = 1/(x - x(P₀))` (or `t = x` if `x(P₀) = ∞`),
whose fibres over the six Weierstrass values contradict `no_quartic_finite` / `no_quartic_infinite`
(`no_index_four_overgroup`).
-/

namespace Paper60.Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction IntermediateField Polynomial
open scoped IntermediateField
open Paper60.Level37.Pencil Paper60.Base37.Upper

local notation "Gal" => CoverField ≃ₐ[ℂ] CoverField

section

variable (G : Subgroup Gal) [Finite G]

/-- Every value of a generator of `F^G` is taken at some place. -/
theorem exists_place_over {t : CoverField} (ht : Transcendental ℂ t) (hE : fixedField G = ℂ⟮t⟯)
    (r : ℂ) : ∃ P : Place ℂ CoverField, 0 < P.ord (t - algebraMap ℂ CoverField r) := by
  obtain ⟨P, hP⟩ := Place.restrict_surjective (k := ℂ) (F := fixedField G)
    (MeromorphicFunction.isFunctionField (X := CoverCurve))
    ((Place.adicOfIrreducible (irreducible_X_sub_C r)).map (ratEquiv G ht hE))
  refine ⟨P, ?_⟩
  have h1 := ord_aeval_adic G ht hE P r hP (X - C r) (X_sub_C_ne_zero r)
  rw [rootMultiplicity_X_sub_C_self] at h1
  simp only [map_sub, aeval_X, aeval_C] at h1
  have h2 : 0 < Nat.card {g : G // P.map (g : Gal) = P} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, Place.map_refl P⟩⟩, inferInstance⟩
  rw [h1]
  push_cast
  omega

theorem eval_sexticPoly_eq_d0 (r : ℂ) : sexticPoly.eval r = d0 r := by
  simp [sexticPoly, d0]

/-- **Weierstrass places.** Over a root of `f`, the stabilizer in `G` is nontrivial. -/
theorem exists_stab_ne_one {x y : CoverField} (hx : Transcendental ℂ x)
    (hE : fixedField G = ℂ⟮x⟯) (hy : y ^ 2 = aeval x sexticPoly) (P : Place ℂ CoverField)
    (r : ℂ) (hr : d0 r = 0) (hP : 0 < P.ord (x - algebraMap ℂ CoverField r)) :
    ∃ g : G, g ≠ 1 ∧ P.map (g : Gal) = P := by
  classical
  obtain ⟨-, hres⟩ := ord_sub_eq_card G hx hE P r hP
  have h1 := ord_aeval_adic G hx hE P r hres sexticPoly sexticPoly_ne_zero
  have hsep : sexticPoly.Separable :=
    PerfectField.separable_iff_squarefree.mpr squarefree_sexticPoly
  have hroot : sexticPoly.IsRoot r := by rw [IsRoot, eval_sexticPoly_eq_d0, hr]
  have hm : rootMultiplicity r sexticPoly = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hsep r)
      ((rootMultiplicity_pos sexticPoly_ne_zero).mpr hroot)
  rw [hm, ← hy, Place.ord_pow] at h1
  have h2 : 0 < Nat.card {g : G // P.map (g : Gal) = P} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, Place.map_refl P⟩⟩, inferInstance⟩
  have h3 : 1 < Nat.card {g : G // P.map (g : Gal) = P} := by
    push_cast at h1
    omega
  have : Nontrivial {g : G // P.map (g : Gal) = P} := Finite.one_lt_card_iff_nontrivial.mp h3
  obtain ⟨g, hg⟩ := exists_ne (⟨1, Place.map_refl P⟩ : {g : G // P.map (g : Gal) = P})
  exact ⟨g.1, fun h ↦ hg (Subtype.ext h), g.2⟩

end

section

variable {S K : Subgroup Gal} [Finite S] [Finite K]

omit [Finite K] in
/-- The fibre conditions at all six Weierstrass values, for a generator `t` of `F^S`
in which `x - r` vanishes exactly where `t - τ r` does. -/
theorem fiber_all {x y t : CoverField} (hx : Transcendental ℂ x) (hEx : fixedField S = ℂ⟮x⟯)
    (hy : y ^ 2 = aeval x sexticPoly) (ht : Transcendental ℂ t) (hEt : fixedField S = ℂ⟮t⟯)
    (p : ℂ[X]) (hp4 : p.natDegree = 4) (hinv : ∀ k : K, (k : Gal) (aeval t p) = aeval t p)
    (hW : ∀ P : Place ℂ CoverField, (∃ s : S, s ≠ 1 ∧ P.map (s : Gal) = P) →
      ∃ k : K, ∀ s : S, (P.map (k : Gal)).map (s : Gal) = P.map (k : Gal) → s = 1)
    (τ : ℂ → ℂ)
    (hτ : ∀ r : ℂ, d0 r = 0 → ∀ P : Place ℂ CoverField,
      0 < P.ord (x - algebraMap ℂ CoverField r) → 0 < P.ord (t - algebraMap ℂ CoverField (τ r)))
    (r : ℂ) (hr : d0 r = 0) :
    (derivative p).eval (τ r) ≠ 0 ∧ ∃ c, (derivative p).eval c = 0 ∧ p.eval c = p.eval (τ r) := by
  obtain ⟨P, hP⟩ := exists_place_over S hx hEx r
  have hns := exists_stab_ne_one S hx hEx hy P r hr hP
  obtain ⟨k, hk⟩ := hW P hns
  exact fiber_conditions ht hEt p hp4 hinv P (τ r) (hτ r hr P hP) hns k hk

/-- **No index-four overgroup with the orbit and fibre properties.** -/
theorem no_index_four_overgroup (hSK : S ≤ K) (hS : Nat.card S = 6) (hK : Nat.card K = 24)
    {x y : CoverField} (hx : Transcendental ℂ x) (hE : fixedField S = ℂ⟮x⟯)
    (hy : y ^ 2 = aeval x sexticPoly) (P₀ : Place ℂ CoverField)
    (htriv : ∀ s : S, P₀.map (s : Gal) = P₀ → s = 1)
    (horbit : ∀ k : K, ∃ s : S, P₀.map (k : Gal) = P₀.map (s : Gal))
    (hW : ∀ P : Place ℂ CoverField, (∃ s : S, s ≠ 1 ∧ P.map (s : Gal) = P) →
      ∃ k : K, ∀ s : S, (P.map (k : Gal)).map (s : Gal) = P.map (k : Gal) → s = 1) :
    False := by
  classical
  rcases lt_or_ge (P₀.ord x) 0 with hpole | hfin
  · -- `x` has a pole at `P₀`: work with `t = x`
    obtain ⟨p, hp4, hinv⟩ := exists_quartic hSK hS hK hx hE P₀ hpole htriv horbit
    exact no_quartic_infinite p hp4 fun r hr ↦
      fiber_all hx hE hy hx hE p hp4 hinv hW id (fun _ _ _ h ↦ h) r hr
  · -- `x(P₀) = x₀` finite: work with `t = 1/(x - x₀)`
    obtain ⟨x0, hx0⟩ := exists_value S hx hE P₀ hfin
    have hc : d0 x0 ≠ 0 := by
      intro hd
      obtain ⟨s, hs1, hs⟩ := exists_stab_ne_one S hx hE hy P₀ x0 hd hx0
      exact hs1 (htriv s hs)
    set u := x - algebraMap ℂ CoverField x0 with hu
    have hu0 : u ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hx0; exact lt_irrefl _ hx0
    set t := u⁻¹ with ht_def
    have htpole : P₀.ord t < 0 := by rw [ht_def, Place.ord_inv]; omega
    have ht : Transcendental ℂ t := fun h ↦
      (Place.ord_eq_zero_of_isAlgebraic (P := P₀) h ▸ htpole).false
    have hxt : ℂ⟮t⟯ = ℂ⟮x⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        exact inv_mem (sub_mem (mem_adjoin_simple_self ℂ x)
          (IntermediateField.algebraMap_mem _ x0))
      · rw [adjoin_simple_le_iff]
        have : x = t⁻¹ + algebraMap ℂ CoverField x0 := by rw [ht_def, inv_inv, hu]; ring
        rw [this]
        exact add_mem (inv_mem (mem_adjoin_simple_self ℂ t))
          (IntermediateField.algebraMap_mem _ x0)
    have hEt : fixedField S = ℂ⟮t⟯ := hE.trans hxt.symm
    obtain ⟨p, hp4, hinv⟩ := exists_quartic hSK hS hK ht hEt P₀ htpole htriv horbit
    refine no_quartic_finite x0 hc p hp4 fun r hr ↦
      fiber_all hx hE hy ht hEt p hp4 hinv hW (fun r ↦ 1 / (r - x0)) ?_ r hr
    intro r hr P hP
    have hrx0 : r - x0 ≠ 0 := fun h ↦ hc (by rw [sub_eq_zero.mp h] at hr; exact hr)
    set v := x - algebraMap ℂ CoverField r
    have hv0 : v ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hP; exact lt_irrefl _ hP
    have hcr : algebraMap ℂ CoverField (r - x0) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ CoverField).injective).mpr hrx0
    have huv : u = v + algebraMap ℂ CoverField (r - x0) := by
      simp only [hu, v, map_sub]; ring
    have hordu : P.ord u = 0 := by
      rw [huv, Place.ord_add_eq_min_of_ord_ne P hv0 hcr (by rw [Place.ord_algebraMap]; omega),
        Place.ord_algebraMap]
      omega
    have hid : t - algebraMap ℂ CoverField (1 / (r - x0)) =
        -(v * u⁻¹ * (algebraMap ℂ CoverField (r - x0))⁻¹) := by
      rw [ht_def, map_div₀, map_one]
      field_simp
      rw [huv]
      ring
    have hinv0 : (algebraMap ℂ CoverField (r - x0))⁻¹ ≠ 0 := inv_ne_zero hcr
    rw [hid, Place.ord_neg, Place.ord_mul P (mul_ne_zero hv0 (inv_ne_zero hu0)) hinv0,
      Place.ord_mul P hv0 (inv_ne_zero hu0), Place.ord_inv, Place.ord_inv, hordu,
      Place.ord_algebraMap]
    omega

end

end Paper60.Level37

#print axioms Paper60.Level37.exists_place_over
#print axioms Paper60.Level37.exists_stab_ne_one
#print axioms Paper60.Level37.no_index_four_overgroup
