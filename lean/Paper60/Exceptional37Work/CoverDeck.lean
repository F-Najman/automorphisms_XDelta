import Paper60.Exceptional37Work.CoverDescent

/-! # The deck group of `X_Δ₃₇(37) → X₀(37)` and a reduction of the upper bound

* `deckGroup`: the automorphisms of `X_Δ₃₇(37)` over the identity of `X₀(37)`; it has order three
  (`card_deckGroup`), acts freely (`deck_eq_one_of_apply_eq`) and transitively on every fiber
  (`exists_deck_of_fiber`).
* `FpfOrderThreeAreDeck`: every fixed-point-free automorphism of order three of `X_Δ₃₇(37)` is a
  deck transformation.
* `card_delta37_aut_eq_twelve_iff_fpf`: `#Aut(X_Δ₃₇(37)) = 12` if and only if
  `FpfOrderThreeAreDeck`.  One direction: a conjugate of a nontrivial deck transformation is
  again fixed-point free of order three, hence a deck transformation, so every automorphism
  normalizes the deck group, preserves the fibers and descends (`card_delta37_aut_eq_twelve_iff`).
  Conversely, if every automorphism descends, an automorphism of order three descends to an
  automorphism `a` of `X₀(37)` with `a ^ 3 = 1`, and `a = 1` since `#Aut(X₀(37)) = 4`. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface
open scoped Manifold

/-- The deck group: automorphisms of `X_Δ₃₇(37)` over the identity of `X₀(37)`. -/
def deckGroup : Subgroup (Analytic.Aut H) where
  carrier := {v | ∀ x, forgetful (v x) = forgetful x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => by
    change forgetful (a (b x)) = forgetful x
    rw [ha, hb]
  inv_mem' := fun {v} hv x => by
    have h := hv (v.symm x)
    change forgetful (v.symm x) = forgetful x
    rw [← h]
    simp

theorem mem_deckGroup {v : Analytic.Aut H} :
    v ∈ deckGroup ↔ ∀ x, forgetful (v x) = forgetful x := Iff.rfl

theorem diamond_mem_deckGroup (g : GR) : diamond g ∈ deckGroup := diamond_over' g

/-- A deck transformation with a fixed point is the identity. -/
theorem deck_eq_one_of_apply_eq {v : Analytic.Aut H} (hv : v ∈ deckGroup) {x : CoverCurve}
    (h : v x = x) : v = 1 :=
  lift_eq_of_apply_eq (a := 1) hv (fun _ => rfl) x h

/-- The deck group acts transitively on each fiber. -/
theorem exists_deck_of_fiber {x y : CoverCurve} (h : forgetful y = forgetful x) :
    ∃ i : Fin 3, y = diamond (rep i) x := by
  let f : Fin 3 → {z : CoverCurve // forgetful z = forgetful x} :=
    fun i => ⟨diamond (rep i) x, diamond_over' _ x⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : diamond (rep i) x = diamond (rep j) x := congrArg Subtype.val hij
    exact diamond_rep_injective (lift_eq_of_apply_eq (a := 1) (diamond_over' _)
      (diamond_over' _) x h1)
  haveI : Finite {z : CoverCurve // forgetful z = forgetful x} :=
    Nat.finite_of_card_ne_zero (by rw [forgetful_card_fiber]; norm_num)
  have hb := hf.bijective_of_nat_card_le (by rw [forgetful_card_fiber]; simp)
  obtain ⟨i, hi⟩ := hb.2 ⟨y, h⟩
  exact ⟨i, (congrArg Subtype.val hi).symm⟩

/-- The deck group has order three. -/
theorem card_deckGroup : Nat.card deckGroup = 3 := by
  obtain ⟨x₀⟩ : Nonempty CoverCurve := ⟨forgetful.surjective.hasRightInverse.choose
    (Classical.arbitrary BaseCurve)⟩
  apply le_antisymm
  · let f : deckGroup → {z : CoverCurve // forgetful z = forgetful x₀} :=
      fun v => ⟨v.1 x₀, v.2 x₀⟩
    have hf : Function.Injective f := by
      intro v w h
      exact Subtype.ext (lift_eq_of_apply_eq (a := 1) v.2 w.2 x₀ (congrArg Subtype.val h))
    haveI : Finite {z : CoverCurve // forgetful z = forgetful x₀} :=
      Nat.finite_of_card_ne_zero (by rw [forgetful_card_fiber]; norm_num)
    have := Nat.card_le_card_of_injective f hf
    rwa [forgetful_card_fiber] at this
  · let f : Fin 3 → deckGroup := fun i => ⟨diamond (rep i), diamond_mem_deckGroup _⟩
    have hf : Function.Injective f := fun i j h => diamond_rep_injective (congrArg Subtype.val h)
    simpa using Nat.card_le_card_of_injective f hf

theorem orderOf_deck {d : Analytic.Aut H} (hd : d ∈ deckGroup) (h1 : d ≠ 1) : orderOf d = 3 := by
  have hdvd : orderOf (⟨d, hd⟩ : deckGroup) ∣ 3 := card_deckGroup ▸ orderOf_dvd_natCard _
  rw [Subgroup.orderOf_mk] at hdvd
  rcases (Nat.dvd_prime (by norm_num)).mp hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) h1
  · exact h

/-- **The remaining input**: every fixed-point-free automorphism of order three of
`X_Δ₃₇(37)` is a deck transformation of `X_Δ₃₇(37) → X₀(37)`. -/
def FpfOrderThreeAreDeck : Prop :=
  ∀ v : Analytic.Aut H, orderOf v = 3 → (∀ x, v x ≠ x) → v ∈ deckGroup

/-- Under `FpfOrderThreeAreDeck`, every automorphism maps fibers into fibers. -/
theorem fiber_of_fpf (h : FpfOrderThreeAreDeck) (β : Analytic.Aut H) (x y : CoverCurve)
    (hxy : forgetful x = forgetful y) : forgetful (β x) = forgetful (β y) := by
  obtain ⟨i, rfl⟩ := exists_deck_of_fiber hxy.symm
  set d := diamond (rep i)
  by_cases hd1 : d = 1
  · rw [hd1]; rfl
  let v : Analytic.Aut H := β * d * β⁻¹
  have hv3 : orderOf v = 3 := by
    rw [show v = MulAut.conj β d from rfl, MulEquiv.orderOf_eq]
    exact orderOf_deck (diamond_mem_deckGroup _) hd1
  have hvfix : ∀ z, v z ≠ z := by
    intro z hz
    apply hd1
    refine deck_eq_one_of_apply_eq (diamond_mem_deckGroup _) (x := β⁻¹ z) ?_
    have : β (d (β⁻¹ z)) = z := hz
    have e := congrArg (fun t => β⁻¹ t) this
    simpa using e
  have hv := h v hv3 hvfix (β x)
  have e : v (β x) = β (d x) := by
    change β (d (β⁻¹ (β x))) = β (d x)
    simp
  rw [e] at hv
  exact hv.symm

/-- **Conditional upper bound.** -/
theorem card_delta37_aut_of_fpf (h : FpfOrderThreeAreDeck) :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 :=
  card_delta37_aut_eq_twelve_iff.mpr (descends_of_forall_fiber (fiber_of_fpf h))

/-- Conversely, `#Aut = 12` forces every automorphism of order three to be a deck
transformation. -/
theorem fpf_of_card (h : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12) :
    FpfOrderThreeAreDeck := by
  intro v hv3 _
  obtain ⟨a, ha⟩ := card_delta37_aut_eq_twelve_iff.mp h v
  have hpow : ∀ n : ℕ, ∀ x, forgetful ((v ^ n) x) = (a ^ n) (forgetful x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ]
      change forgetful ((v ^ n) (v x)) = (a ^ n) (a (forgetful x))
      rw [ih, ha]
  have ha3 : a ^ 3 = 1 := by
    apply Diffeomorph.ext
    intro y
    obtain ⟨x, rfl⟩ := forgetful.surjective y
    rw [← hpow 3 x, ← hv3, pow_orderOf_eq_one]
    rfl
  haveI := finiteBaseAut
  have h4 : orderOf a ∣ 4 := card_baseAut ▸ orderOf_dvd_natCard a
  have h3 : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one ha3
  have h1 : orderOf a = 1 := by
    have := Nat.dvd_gcd h3 h4
    simpa using this
  rw [orderOf_eq_one_iff] at h1
  intro x
  rw [ha, h1]
  rfl

/-- **`#Aut(X_Δ₃₇(37)) = 12` if and only if every fixed-point-free automorphism of order three is
a deck transformation.** -/
theorem card_delta37_aut_eq_twelve_iff_fpf :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 ↔ FpfOrderThreeAreDeck :=
  ⟨fpf_of_card, card_delta37_aut_of_fpf⟩

end Level37
end Paper60

#print axioms Paper60.Level37.card_deckGroup
#print axioms Paper60.Level37.exists_deck_of_fiber
#print axioms Paper60.Level37.card_delta37_aut_of_fpf
#print axioms Paper60.Level37.card_delta37_aut_eq_twelve_iff_fpf
