import Paper60.Level63LiftComparison
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-! The two-torsion divisor class of the double cover in Proposition 9.1. -/

namespace Paper60.Level63

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open MeromorphicFunction
open scoped Manifold OnePoint

noncomputable section

local instance : CompactSpace BaseCurve :=
  (CongruenceSubgroup.Gamma0 63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

abbrev Div := (orderSystem BaseCurve).principalDivisor

/-- Only squares can have trivial principal divisor over the complex constants. -/
private theorem square_of_div_zero (u : Additive BaseFieldˣ) (hu : Div u = 0) :
    IsSquare (u.toMul : BaseField) := by
  let f : BaseField := u.toMul
  have hc : f ∈ Set.range (algebraMap ℂ BaseField) := by
    by_contra hn
    have hne := f.exists_apply_ne_of_notMem_range_algebraMap hn
    let F : FiniteHolomorphicMap BaseCurve (OnePoint ℂ) := .ofMDifferentiable f.mdifferentiable hne
    obtain ⟨x, hx⟩ := F.surjective ∞
    have h := coe_coeff_principalDivisor_orderSystem u x
    change ((WeilDivisor.coeff (Div u) x : ℤ) : WithTop ℤ) = order x f at h
    rw [hu, WeilDivisor.coeff_zero, order_eq_neg_localMultiplicity hne hx] at h
    have hp := localMultiplicity_pos F x
    change 0 < localMultiplicity f x at hp
    norm_cast at h
    omega
  obtain ⟨c, hc⟩ := hc
  change IsSquare f
  rw [← hc]
  exact (IsAlgClosed.isSquare c).map _

private def halfDiv (D : WeilDivisor BaseCurve) : WeilDivisor BaseCurve :=
  D.mapRange (fun z => z / 2) (by decide)

private theorem eq_twice_halfDiv (d : BaseField) (hd : d ≠ 0)
    (p : CoverField ≃ₐ[BaseField] DoubleCover.Cover d) :
    let u := Additive.ofMul (Units.mk0 d hd)
    halfDiv (Div u) + halfDiv (Div u) = Div u := by
  intro u
  ext x
  change (WeilDivisor.coeff (Div u) x) / 2 + (WeilDivisor.coeff (Div u) x) / 2 = _
  obtain ⟨n, hn⟩ := even_order_of_kummer_presentation p x
  have hv := (coe_coeff_principalDivisor_orderSystem u x).trans hn
  have hh := WithTop.coe_injective hv
  change WeilDivisor.coeff (Div u) x = n + n at hh
  change _ + _ = WeilDivisor.coeff (Div u) x
  omega

/-- An even principal divisor represents a square precisely when its half is principal.
This uses that all nonzero constants on the compact complex base are squares. -/
theorem square_iff_half_principal (u : Additive BaseFieldˣ) (D : WeilDivisor BaseCurve)
    (hD : D + D = Div u) :
    IsSquare (u.toMul : BaseField) ↔ (orderSystem BaseCurve).divisorClass D = 0 := by
  let S := orderSystem BaseCurve
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      intro h
      exact u.toMul.ne_zero (by simp [hb, h])
    let v := Additive.ofMul (Units.mk0 b hb0)
    have hv : u = v + v := by
      apply Additive.toMul.injective
      exact Units.ext hb
    have ht : D + D = Div v + Div v := hD.trans (by rw [hv]; exact S.principalDivisor_add _ _)
    have he : D = Div v := by
      ext x
      have := congrArg (fun E => WeilDivisor.coeff E x) ht
      simp only [WeilDivisor.coeff_add] at this
      omega
    rw [he]
    exact S.divisorClass_principalDivisor v
  · intro h
    obtain ⟨v, hv⟩ := S.divisorClass_eq_zero_iff.mp h
    change Div v = D at hv
    have hc : Div (u - (v + v)) = 0 := by
      change S.principalHom (u - (v + v)) = 0
      rw [map_sub, map_add]
      change Div u - (Div v + Div v) = 0
      rw [hv, hD, sub_self]
    obtain ⟨b, hb⟩ := square_of_div_zero _ hc
    simp only [toMul_sub, toMul_add, Units.val_div_eq_div_val, Units.val_mul] at hb
    refine ⟨b * v.toMul, ?_⟩
    rw [(div_eq_iff (mul_ne_zero v.toMul.ne_zero v.toMul.ne_zero)).mp hb]
    ring

/-- The nonzero degree-zero divisor class attached to the exceptional cover
has order two. Its double as a divisor is the principal divisor of a Kummer generator. -/
theorem exists_cover_class :
    ∃ (d : BaseField) (hd : d ≠ 0) (D : WeilDivisor BaseCurve),
      Nonempty (CoverField ≃ₐ[BaseField] DoubleCover.Cover d) ∧
      D + D = Div (Additive.ofMul (Units.mk0 d hd)) ∧ WeilDivisor.degree D = 0 ∧
      (orderSystem BaseCurve).divisorClass D ≠ 0 ∧
      (orderSystem BaseCurve).divisorClass D + (orderSystem BaseCurve).divisorClass D = 0 := by
  obtain ⟨d, hn, ⟨p⟩, _⟩ := functionField_lifting
  have hd : d ≠ 0 := fun h => hn (h ▸ ⟨0, by simp⟩)
  let u := Additive.ofMul (Units.mk0 d hd)
  let D := halfDiv (Div u)
  have he : D + D = Div u := eq_twice_halfDiv d hd p
  refine ⟨d, hd, D, ⟨p⟩, he, ?_, fun h => hn ((square_iff_half_principal u D he).mpr h), ?_⟩
  · have hh := congrArg WeilDivisor.degree he
    rw [map_add, degree_principalDivisor u] at hh
    omega
  · rw [← map_add, he]
    exact (orderSystem BaseCurve).divisorClass_principalDivisor u


/-- A base automorphism considered as a finite holomorphic map for divisor pullback. -/
def baseAutMap (a : Analytic.Aut (CongruenceSubgroup.Gamma0 63)) :
    FiniteHolomorphicMap BaseCurve BaseCurve :=
  .ofMDifferentiable (a.contMDiff.mdifferentiable (by simp)) (by
    have := ChartedSpace.perfectSpace (H := ℂ) (X := BaseCurve)
    obtain ⟨x, y, h⟩ := (PerfectSpace.nontrivial BaseCurve).exists_pair_ne
    exact ⟨x, y, a.injective.ne h⟩)

/-- The square-class and divisor-class tests for one base automorphism agree. -/
theorem square_ratio_iff_fixes_class (a : Analytic.Aut (CongruenceSubgroup.Gamma0 63))
    (d : BaseField) (hd : d ≠ 0) (D : WeilDivisor BaseCurve)
    (hD : D + D = Div (Additive.ofMul (Units.mk0 d hd))) :
    IsSquare (comapAlgEquiv a d / d) ↔
      (orderSystem BaseCurve).divisorClass (divisorPullback (baseAutMap a) D) =
      (orderSystem BaseCurve).divisorClass D := by
  let u := Units.mk0 d hd
  let v := Units.map (comapAlgEquiv a).toMonoidHom u
  let w := Additive.ofMul v - Additive.ofMul u
  let F := baseAutMap a
  have hp : Div (Additive.ofMul v) = divisorPullback F (Div (Additive.ofMul u)) := by
    exact principalDivisor_comap F u
  have he : (divisorPullback F D - D) + (divisorPullback F D - D) = Div w := by
    change _ = (orderSystem BaseCurve).principalHom (Additive.ofMul v - Additive.ofMul u)
    rw [map_sub]
    change _ = Div (Additive.ofMul v) - Div (Additive.ofMul u)
    rw [hp, ← hD, map_add]
    abel
  exact (square_iff_half_principal w _ he).trans (by rw [map_sub, sub_eq_zero])

/-- The nonzero two-torsion class of this particular unramified double cover detects
precisely its liftable base automorphisms, and each stabilizer element has two lifts. -/
theorem cover_class_lifting :
    ∃ D : WeilDivisor BaseCurve, WeilDivisor.degree D = 0 ∧
      (orderSystem BaseCurve).divisorClass D ≠ 0 ∧
      (orderSystem BaseCurve).divisorClass D + (orderSystem BaseCurve).divisorClass D = 0 ∧
      ∀ a : Analytic.Aut (CongruenceSubgroup.Gamma0 63),
        let fixed := (orderSystem BaseCurve).divisorClass (divisorPullback (baseAutMap a) D) =
          (orderSystem BaseCurve).divisorClass D
        (Nonempty (CurveLifts a) ↔ fixed) ∧ (fixed → Nat.card (CurveLifts a) = 2) := by
  obtain ⟨d, hn, ⟨p⟩, _, hall⟩ := biholomorphic_lifting
  have hd : d ≠ 0 := fun h => hn (h ▸ ⟨0, by simp⟩)
  let u := Additive.ofMul (Units.mk0 d hd)
  let D := halfDiv (Div u)
  have he : D + D = Div u := eq_twice_halfDiv d hd p
  refine ⟨D, ?_, fun h => hn ((square_iff_half_principal u D he).mpr h), ?_, fun a => ?_⟩
  · have hh := congrArg WeilDivisor.degree he
    rw [map_add, degree_principalDivisor u] at hh
    omega
  · rw [← map_add, he]
    exact (orderSystem BaseCurve).divisorClass_principalDivisor u
  · have hf := square_ratio_iff_fixes_class a d hd D he
    exact ⟨(hall a).1.trans hf, fun h => (hall a).2 (hf.mpr h)⟩

end
end Paper60.Level63
