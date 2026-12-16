import Paper60.OpusBases.Deck96Conj
import Paper60.Level63Lifts
import Paper60.X0Aut.Level48
import Paper60.X0Batch.Basic

/-! # Descent of the centralizer of the deck involution along `X₀(96) → X₀(48)`

Ported from `Row48Hecke/Cover.lean` and `OpusFour/Row38/Cover.lean` to the cover
`Cover96.proj : X₀(96) → X₀(48)` of degree two (ramified at eight points).

* `exists_deck_of_proj_eq`: two points with the same image differ by an element of `Γ₀(48)`;
  `deck48_eq_one_or`: such an element induces `1` or `deck96` (index two). Hence `fibre`.
* `over_eq`: an automorphism over `X₀(48)` is `1` or `deck96` (the automorphisms over the base
  inject into the Galois group of the degree-two extension of function fields).
* `descends_of_commute`: an automorphism commuting with `deck96` descends to `X₀(48)`.
* `card_centralizer_le`: the centralizer of `deck96` in `Aut(X₀(96))` has at most
  `2 · #Aut(X₀(48)) = 96` elements (`X0Aut.X0_48_full_aut`).

By `Deck96Conj.not_normal` the deck involution is not central, so this bounds only the
centralizer. -/

namespace Paper60.OpusBases.Descent96

open TauCeti TauCeti.RiemannSurface MeromorphicFunction MulAction CongruenceSubgroup
open Paper60.OpusFour.Cover96 Paper60.Analytic
open scoped MatrixGroups Manifold UpperHalfPlane

noncomputable section

abbrev X96 := Analytic.Curve (gammaDelta 96 ⊤)
abbrev X48 := Analytic.Curve (gammaDelta 48 ⊤)

local instance : CompactSpace X96 :=
  (gammaDelta 96 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : CompactSpace X48 :=
  (gammaDelta 48 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The automorphism of `X₀(96)` induced by an element of `Γ₀(48)`. -/
def deck48 (g : Γ48) : Aut (gammaDelta 96 ⊤) := normalizerAut ⟨g, le_normalizer g.2⟩

private theorem deck48_ofQuotient (g : Γ48) (z : ℍ) :
    deck48 g (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' ((g : PSL(2, ℝ)) • z)) :=
  rfl

private theorem deck48_ofCusp (g : Γ48) (C : Γ96.CuspOrbit) (c : OnePoint ℝ)
    (hc : (C : Γ96.BoundaryOrbit) = Quotient.mk'' c) :
    ∃ C' : Γ96.CuspOrbit, deck48 g (.ofCusp C) = .ofCusp C' ∧
      (C' : Γ96.BoundaryOrbit) = Quotient.mk'' ((g : PSL(2, ℝ)) • c) := by
  refine ⟨_, rfl, ?_⟩
  change Quotient.congr _ _ (C : Γ96.BoundaryOrbit) = _
  rw [hc]
  rfl

/-- **Fibres of `X₀(96) → X₀(48)` are `Γ₀(48)`-orbits.** -/
theorem exists_deck_of_proj_eq {x y : X96} (he : proj x = proj y) :
    ∃ g : Γ48, deck48 g y = x := by
  cases x with
  | ofQuotient p =>
    cases y with
    | ofQuotient q =>
      induction p using Quotient.inductionOn' with
      | h z =>
        induction q using Quotient.inductionOn' with
        | h w =>
          have h1 : (Quotient.mk'' z : orbitRel.Quotient Γ48 ℍ) = Quotient.mk'' w := by
            have he' : (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) :
                Γ48.CompactifiedQuotient) = .ofQuotient (Quotient.mk'' w) := he
            injection he'
          obtain ⟨γ, hγ⟩ := Quotient.exact h1
          refine ⟨γ, ?_⟩
          rw [deck48_ofQuotient]
          congr 1
          exact congrArg Quotient.mk'' hγ
    | ofCusp C =>
      exfalso
      induction p using Quotient.inductionOn' with
      | h z =>
        have he' : (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) :
            Γ48.CompactifiedQuotient) = .ofCusp (Subgroup.cuspOrbitMap coverLe C) := he
        injection he'
  | ofCusp C =>
    cases y with
    | ofQuotient q =>
      exfalso
      induction q using Quotient.inductionOn' with
      | h z =>
        have he' : (Subgroup.CompactifiedQuotient.ofCusp (Subgroup.cuspOrbitMap coverLe C) :
            Γ48.CompactifiedQuotient) = .ofQuotient (Quotient.mk'' z) := he
        injection he'
    | ofCusp C' =>
      have h1 : Subgroup.cuspOrbitMap coverLe C = Subgroup.cuspOrbitMap coverLe C' := by
        have he' : (Subgroup.CompactifiedQuotient.ofCusp (Subgroup.cuspOrbitMap coverLe C) :
            Γ48.CompactifiedQuotient) = .ofCusp (Subgroup.cuspOrbitMap coverLe C') := he
        injection he'
      obtain ⟨c, hc⟩ := Quotient.exists_rep (C : Γ96.BoundaryOrbit)
      obtain ⟨c', hc'⟩ := Quotient.exists_rep (C' : Γ96.BoundaryOrbit)
      have h2 := congrArg Subtype.val h1
      rw [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitMap_val, ← hc, ← hc'] at h2
      obtain ⟨γ, hγ⟩ := Quotient.exact h2
      refine ⟨γ, ?_⟩
      obtain ⟨C'', hC'', hv⟩ := deck48_ofCusp γ C' c' hc'.symm
      rw [hC'']
      congr 1
      apply Subtype.ext
      rw [hv, ← hc]
      exact congrArg Quotient.mk'' hγ

theorem deck48_eq_iff (k k' : Γ48) :
    deck48 k = deck48 k' ↔ ((k : PSL(2, ℝ)))⁻¹ * k' ∈ Γ96 := by
  unfold deck48
  rw [normalizerAut_eq_iff, QuotientGroup.eq]
  rfl

theorem deck48_of_mem (k : Γ48) (hk : (k : PSL(2, ℝ)) ∈ Γ96) : deck48 k = 1 := by
  rw [← normalizerAut_one]
  unfold deck48
  rw [normalizerAut_eq_iff, QuotientGroup.eq]
  change (k : PSL(2, ℝ))⁻¹ * 1 ∈ Γ96
  rw [mul_one]
  exact Γ96.inv_mem hk

theorem deck96_eq : deck96 = deck48 ⟨_, M_mem⟩ := rfl

/-- **An element of `Γ₀(48)` induces `1` or `deck96`.** -/
theorem deck48_eq_one_or (g : Γ48) : deck48 g = 1 ∨ deck48 g = deck96 := by
  have hidx : (Γ96.subgroupOf Γ48).index = 2 := relIndex
  have hM : (⟨_, M_mem⟩ : Γ48) ∉ Γ96.subgroupOf Γ48 := fun h ↦ M_not_mem96 h
  by_cases hg : g ∈ Γ96.subgroupOf Γ48
  · exact Or.inl (deck48_of_mem g hg)
  · right
    rw [deck96_eq, deck48_eq_iff]
    have hm := (Subgroup.mul_mem_iff_of_index_two hidx (a := g⁻¹) (b := ⟨_, M_mem⟩)).mpr
      (iff_of_false (fun h ↦ hg (by simpa using (Γ96.subgroupOf Γ48).inv_mem h)) hM)
    exact hm

theorem fibre {x y : X96} (he : proj x = proj y) : y = x ∨ y = deck96 x := by
  obtain ⟨g, hg⟩ := exists_deck_of_proj_eq he.symm
  rcases deck48_eq_one_or g with h1 | h2
  · left
    rw [← hg, h1]
    rfl
  · right
    rw [← hg, h2]

/-- **An automorphism commuting with `deck96` descends to `X₀(48)`.** -/
theorem descends_of_commute (u : Aut (gammaDelta 96 ⊤)) (hu : Commute u deck96) :
    ∃ v : Aut (gammaDelta 48 ⊤), ∀ x, proj (u x) = v (proj x) := by
  let f := proj
  have hpres (w : Aut (gammaDelta 96 ⊤)) (hw : Commute w deck96) {x y : X96}
      (he : f x = f y) : f (w x) = f (w y) := by
    rcases fibre he with rfl | rfl
    · rfl
    · have hc : w (deck96 x) = deck96 (w x) := DFunLike.congr_fun hw.eq x
      change proj (w x) = proj (w (deck96 x))
      rw [hc, deck96_over]
  have hnc : ∃ x y, (f ∘ u) x ≠ (f ∘ u) y := by
    obtain ⟨x, y, hxy⟩ := f.nonconstant
    exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
  let fu := FiniteHolomorphicMap.ofMDifferentiable
    (f.holomorphic.comp (u.mdifferentiable (by simp))) hnc
  have hcompat (x y : X96) : f x = f y ↔ fu x = fu y := by
    change f x = f y ↔ f (u x) = f (u y)
    refine ⟨hpres u hu, fun he ↦ ?_⟩
    have hh := hpres u⁻¹ hu.inv_left he
    simpa only [Diffeomorph.inv_apply, u.symm_apply_apply] using hh
  obtain ⟨v, hv, _⟩ := f.existsUnique_biholomorph_comp_eq fu hcompat
  exact ⟨v, fun x ↦ (congrFun hv x).symm⟩

set_option maxHeartbeats 2000000 in
/-- **An automorphism over `X₀(48)` is `1` or `deck96`.** -/
theorem over_eq {d : Aut (gammaDelta 96 ⊤)} (hd : ∀ x, proj (d x) = proj x) (hd1 : d ≠ 1) :
    d = deck96 := by
  classical
  let π := proj
  let : Algebra (MeromorphicFunction X48) (MeromorphicFunction X96) :=
    (comapₐ π π.holomorphic π.nonconstant).toRingHom.toAlgebra
  have hrank : Module.finrank (MeromorphicFunction X48) (MeromorphicFunction X96) = degree π :=
    finrank_meromorphicFunction_eq_degree π rfl
  have hdeg : degree π = 2 := cover.1
  let : FiniteDimensional (MeromorphicFunction X48) (MeromorphicFunction X96) :=
    Module.finite_of_finrank_pos (by rw [hrank, hdeg]; norm_num)
  let σ : {w : Aut (gammaDelta 96 ⊤) // ∀ x, π (w x) = π x} →
      (MeromorphicFunction X96 ≃ₐ[MeromorphicFunction X48] MeromorphicFunction X96) :=
    fun w => AlgEquiv.ofRingEquiv (f := (MeromorphicComparison.comapEquiv
      (X := X96) (Y := X96) w.val).toRingEquiv) (fun a =>
        MeromorphicFunction.ext (fun x => congrArg a (w.property x)))
  have hi : Function.Injective σ := by
    intro a b hab
    apply Subtype.ext
    apply (MeromorphicComparison.comapEquiv (X := X96) (Y := X96)).injective
    ext t : 1
    exact congrArg (fun e : MeromorphicFunction X96 ≃ₐ[MeromorphicFunction X48]
      MeromorphicFunction X96 => e t) hab
  have hcard : Nat.card (MeromorphicFunction X96 ≃ₐ[MeromorphicFunction X48]
      MeromorphicFunction X96) ≤ 2 :=
    (Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le).trans_eq (hrank.trans hdeg)
  let one : {w : Aut (gammaDelta 96 ⊤) // ∀ x, π (w x) = π x} := ⟨1, fun _ ↦ rfl⟩
  let dd : {w : Aut (gammaDelta 96 ⊤) // ∀ x, π (w x) = π x} := ⟨deck96, deck96_over⟩
  let d' : {w : Aut (gammaDelta 96 ⊤) // ∀ x, π (w x) = π x} := ⟨d, hd⟩
  have hne1 : dd ≠ one := fun h ↦ deck96_ne_one (congrArg Subtype.val h)
  by_contra hdd
  have hne2 : d' ≠ one := fun h ↦ hd1 (congrArg Subtype.val h)
  have hne3 : d' ≠ dd := fun h ↦ hdd (congrArg Subtype.val h)
  have := Finite.of_injective σ hi
  let _ := Fintype.ofFinite {w : Aut (gammaDelta 96 ⊤) // ∀ x, π (w x) = π x}
  have h3 : 3 ≤ Nat.card {w : Aut (gammaDelta 96 ⊤) // ∀ x, π (w x) = π x} := by
    have : ({one, dd, d'} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1.symm, hne2.symm⟩
    rw [← this, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have := Nat.card_le_card_of_injective σ hi
  omega

/-- **`#C(deck96) ≤ 2 · #Aut(X₀(48)) = 96`.** -/
theorem card_centralizer_le :
    Nat.card (Subgroup.centralizer {deck96} : Subgroup (Aut (gammaDelta 96 ⊤))) ≤ 96 := by
  classical
  have : Finite (Aut (gammaDelta 48 ⊤)) :=
    X0Batch.finite_aut (N := 48) X0Aut.X0_48_full_aut.1 (by norm_num)
  have h48 : Nat.card (Aut (gammaDelta 48 ⊤)) = 48 := X0Aut.X0_48_full_aut.2.1
  let C := (Subgroup.centralizer {deck96} : Subgroup (Aut (gammaDelta 96 ⊤)))
  have hcomm : ∀ u : C, Commute (u : Aut (gammaDelta 96 ⊤)) deck96 := fun u ↦
    Subgroup.mem_centralizer_singleton_iff.mp u.2
  choose Φ hΦ using fun u : C ↦ descends_of_commute u (hcomm u)
  -- two elements with the same descent differ by an automorphism over the base
  have hfib : ∀ u u' : C, Φ u = Φ u' →
      (u' : Aut (gammaDelta 96 ⊤)) = u ∨ (u' : Aut (gammaDelta 96 ⊤)) = u * deck96 := by
    intro u u' he
    let w : Aut (gammaDelta 96 ⊤) := (u : Aut (gammaDelta 96 ⊤))⁻¹ * u'
    have hw : ∀ x, proj (w x) = proj x := by
      intro x
      have h1 : proj ((u : Aut (gammaDelta 96 ⊤)) (w x)) = Φ u (proj (w x)) := hΦ u (w x)
      have h2 : (u : Aut (gammaDelta 96 ⊤)) (w x) = (u' : Aut (gammaDelta 96 ⊤)) x := by
        change (u : Aut (gammaDelta 96 ⊤))
          ((u : Aut (gammaDelta 96 ⊤)).symm ((u' : Aut (gammaDelta 96 ⊤)) x)) = _
        exact (u : Aut (gammaDelta 96 ⊤)).apply_symm_apply _
      rw [h2, hΦ u', he] at h1
      exact ((Φ u').injective h1).symm
    by_cases hw1 : w = 1
    · left
      have : (u : Aut (gammaDelta 96 ⊤))⁻¹ * u' = 1 := hw1
      exact (inv_mul_eq_one.mp this).symm
    · right
      have h := over_eq hw hw1
      change (u : Aut (gammaDelta 96 ⊤))⁻¹ * u' = deck96 at h
      rw [← h, mul_inv_cancel_left]
  let rep : Aut (gammaDelta 48 ⊤) → C := Function.invFun Φ
  have hrep : ∀ u, Φ (rep (Φ u)) = Φ u := fun u ↦ Function.invFun_eq ⟨u, rfl⟩
  let ι : C → Aut (gammaDelta 48 ⊤) × Bool := fun u ↦ (Φ u, decide (u = rep (Φ u)))
  have hι : Function.Injective ι := by
    intro u u' h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' := decide_eq_decide.mp h2
    by_cases hu : u = rep (Φ u)
    · have hu' : u' = rep (Φ u') := h2'.mp hu
      rw [hu, hu', h1]
    · have hu' : u' ≠ rep (Φ u') := fun e ↦ hu (h2'.mpr e)
      have a := hfib (rep (Φ u)) u (hrep u)
      have b := hfib (rep (Φ u)) u' (by rw [hrep, h1])
      have hu1 : (u : Aut (gammaDelta 96 ⊤)) ≠ rep (Φ u) := fun e ↦ hu (Subtype.ext e)
      have hu1' : (u' : Aut (gammaDelta 96 ⊤)) ≠ rep (Φ u) := by
        rw [h1]
        exact fun e ↦ hu' (Subtype.ext e)
      apply Subtype.ext
      rw [a.resolve_left hu1, b.resolve_left hu1']
  have hle := Nat.card_le_card_of_injective ι hι
  rw [Nat.card_prod, h48, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  exact hle

end

end Paper60.OpusBases.Descent96

#print axioms Paper60.OpusBases.Descent96.fibre
#print axioms Paper60.OpusBases.Descent96.over_eq
#print axioms Paper60.OpusBases.Descent96.descends_of_commute
#print axioms Paper60.OpusBases.Descent96.card_centralizer_le
