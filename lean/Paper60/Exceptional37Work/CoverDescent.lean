import Paper60.Exceptional37Work.CoverLower
import Paper60.Exceptional37Work.BaseOrder
import TauCeti.Analysis.Complex.RiemannSurface.Descent

/-! # Descent along `X_Δ₃₇(37) → X₀(37)`: exactly twelve automorphisms descend

An automorphism `u` of `X_Δ₃₇(37)` *descends* if there is an automorphism `a` of `X₀(37)` with
`forgetful ∘ u = a ∘ forgetful`.

* `card_descends_le_twelve`: at most twelve automorphisms descend.  A descending `u` is
  determined by its base `a` (four choices, `card_gamma0_37_aut`) and by the image `u x₀` of one
  point, which lies in the three-point fiber over `a (forgetful x₀)` (unique path lifting for the
  covering map `forgetful`).
* `card_descends_eq_twelve`: exactly twelve descend (the twelve lifts of `exists_twelve_lifts`).
* `descends_of_fiber_iff`: an automorphism preserving the fibers of `forgetful` descends.
* `card_delta37_aut_eq_twelve_iff`: `#Aut(X_Δ₃₇(37)) = 12` if and only if every automorphism
  descends. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface
open scoped Manifold

/-- An automorphism of `X_Δ₃₇(37)` descends to `X₀(37)` along the forgetful map. -/
def Descends (u : Analytic.Aut H) : Prop :=
  ∃ a : Analytic.Aut G, ∀ x, forgetful (u x) = a (forgetful x)

theorem finiteBaseAut : Finite (Analytic.Aut G) := Base37.finiteAut37

theorem card_baseAut : Nat.card (Analytic.Aut G) = 4 := card_gamma0_37_aut

/-- Two lifts of the same base automorphism agreeing at one point are equal. -/
theorem lift_eq_of_apply_eq {u v : Analytic.Aut H} {a : Analytic.Aut G}
    (hu : ∀ x, forgetful (u x) = a (forgetful x)) (hv : ∀ x, forgetful (v x) = a (forgetful x))
    (x₀ : CoverCurve) (h : u x₀ = v x₀) : u = v := by
  have he : (forgetful : CoverCurve → BaseCurve) ∘ u = forgetful ∘ v := by
    funext x
    simp only [Function.comp_apply, hu, hv]
  have := forgetful_isCoveringMap.eq_of_comp_eq u.continuous v.continuous he x₀ h
  exact Diffeomorph.ext (congrFun this)

/-- The set of pairs `(a, y)` with `y` in the fiber over `a (forgetful x₀)` has twelve elements. -/
theorem card_pairs (x₀ : CoverCurve) :
    Nat.card {p : Analytic.Aut G × CoverCurve // forgetful p.2 = p.1 (forgetful x₀)} = 12 := by
  classical
  haveI := finiteBaseAut
  letI : Fintype (Analytic.Aut G) := Fintype.ofFinite _
  have hfib : ∀ a : Analytic.Aut G, Nat.card {y : CoverCurve // forgetful y = a (forgetful x₀)} = 3 :=
    fun a => forgetful_card_fiber _
  haveI : ∀ a : Analytic.Aut G, Finite {y : CoverCurve // forgetful y = a (forgetful x₀)} :=
    fun a => Nat.finite_of_card_ne_zero (by rw [hfib a]; norm_num)
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (a : Analytic.Aut G) (y : CoverCurve) => forgetful y = a (forgetful x₀))),
    Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, card_baseAut]

/-- **At most twelve automorphisms of `X_Δ₃₇(37)` descend to `X₀(37)`.** -/
theorem card_descends_le_twelve : Nat.card {u : Analytic.Aut H // Descends u} ≤ 12 := by
  classical
  obtain ⟨x₀⟩ : Nonempty CoverCurve := ⟨forgetful.surjective.hasRightInverse.choose
    (Classical.arbitrary BaseCurve)⟩
  let Φ : {u : Analytic.Aut H // Descends u} →
      {p : Analytic.Aut G × CoverCurve // forgetful p.2 = p.1 (forgetful x₀)} :=
    fun u => ⟨(u.2.choose, u.1 x₀), u.2.choose_spec x₀⟩
  have hΦ : Function.Injective Φ := by
    intro u v h
    have h1 : u.2.choose = v.2.choose := congrArg (fun p => p.1.1) h
    have h2 : u.1 x₀ = v.1 x₀ := congrArg (fun p => p.1.2) h
    apply Subtype.ext
    refine lift_eq_of_apply_eq u.2.choose_spec (fun x => ?_) x₀ h2
    rw [h1]
    exact v.2.choose_spec x
  haveI : Finite {p : Analytic.Aut G × CoverCurve // forgetful p.2 = p.1 (forgetful x₀)} :=
    Nat.finite_of_card_ne_zero (by rw [card_pairs]; norm_num)
  have := Nat.card_le_card_of_injective Φ hΦ
  rwa [card_pairs] at this

/-- **Exactly twelve automorphisms of `X_Δ₃₇(37)` descend to `X₀(37)`.** -/
theorem card_descends_eq_twelve : Nat.card {u : Analytic.Aut H // Descends u} = 12 := by
  refine le_antisymm card_descends_le_twelve ?_
  obtain ⟨base, F, -, hF, hover⟩ := exists_twelve_lifts
  let F' : Fin 4 × Fin 3 → {u : Analytic.Aut H // Descends u} :=
    fun p => ⟨F p, base p.1, hover p⟩
  haveI : Finite {u : Analytic.Aut H // Descends u} := inferInstance
  simpa using Nat.card_le_card_of_injective F' (fun p q h => hF (congrArg Subtype.val h))

/-- An automorphism preserving the fibers of the forgetful map descends. -/
theorem descends_of_fiber_iff {u : Analytic.Aut H}
    (h : ∀ x y, forgetful x = forgetful y ↔ forgetful (u x) = forgetful (u y)) : Descends u := by
  have hc : ∃ x y, (forgetful ∘ u) x ≠ (forgetful ∘ u) y := by
    obtain ⟨x, y, hxy⟩ := forgetful.nonconstant
    exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
  let f : FiniteHolomorphicMap CoverCurve BaseCurve := .ofMDifferentiable
    (forgetful.holomorphic.comp (u.mdifferentiable (by simp))) hc
  obtain ⟨a, ha, -⟩ := forgetful.existsUnique_biholomorph_comp_eq f h
  exact ⟨a, fun x => (congrFun ha x).symm⟩

/-- An automorphism `u` such that every automorphism maps fibers of `forgetful` into fibers
descends (the converse inclusion comes from `u⁻¹`). -/
theorem descends_of_forall_fiber
    (h : ∀ (v : Analytic.Aut H) (x y : CoverCurve), forgetful x = forgetful y →
      forgetful (v x) = forgetful (v y)) (u : Analytic.Aut H) : Descends u := by
  refine descends_of_fiber_iff fun x y => ⟨h u x y, fun hxy => ?_⟩
  have := h u.symm (u x) (u y) hxy
  simpa using this

/-- **`#Aut(X_Δ₃₇(37)) = 12` exactly when every automorphism descends to `X₀(37)`.** -/
theorem card_delta37_aut_eq_twelve_iff :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 ↔ ∀ u : Analytic.Aut H, Descends u := by
  constructor
  · intro h u
    by_contra hu
    have hlt : Nat.card {u : Analytic.Aut H // Descends u} < Nat.card (Analytic.Aut H) :=
      Finite.card_subtype_lt hu
    rw [card_descends_eq_twelve] at hlt
    change 12 < Nat.card (Analytic.Aut (gammaDelta 37 delta37)) at hlt
    omega
  · intro h
    rw [← card_descends_eq_twelve]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv h)).symm

end Level37
end Paper60

#print axioms Paper60.Level37.card_descends_le_twelve
#print axioms Paper60.Level37.card_descends_eq_twelve
#print axioms Paper60.Level37.descends_of_fiber_iff
#print axioms Paper60.Level37.descends_of_forall_fiber
#print axioms Paper60.Level37.card_delta37_aut_eq_twelve_iff
