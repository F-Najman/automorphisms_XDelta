import Paper60.Exceptional37Work.CoverDeck
import Paper60.Exceptional37Work.CoverGenus
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # `X_Δ₃₇(37)`: the deck group is a Sylow 3-subgroup, and `#Aut = 12 m` with `m ≡ 1 (mod 3)`

Let `A = Aut(X_Δ₃₇(37))` and let `D` be the deck group of `X_Δ₃₇(37) → X₀(37)` (order three).

* `mem_deckNormalizer_iff`: an automorphism normalizes `D` if and only if it descends to
  `X₀(37)`; hence `card_deckNormalizer : #N_A(D) = 12`.
* `card_coverAut_eq`: `#A = 12 m` with `m ≡ 1 (mod 3)`.  This is the congruence
  `[N_A(D) : D] ≡ [A : D] (mod 3)` for the `3`-subgroup `D`, together with `12 ∣ #A`.
* `card_coverAut_le`: `#A ≤ 252` (Hurwitz, genus four).
* `card_coverAut_mem`: `#A ∈ {12, 48, 84, 120, 156, 192, 228}`.
* `exists_conj_mem_deck`: every element of order three is conjugate to a deck transformation
  (`D` is a Sylow subgroup); `fixedPointFree_of_orderOf_eq_three`: every automorphism of order
  three is fixed-point free.
* `card_eq_twelve_iff_orderThree_mem_deck`: `#A = 12` if and only if every automorphism of order
  three is a deck transformation. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface
open scoped Manifold Pointwise

/-- The normalizer of the deck group in `Aut(X_Δ₃₇(37))`. -/
noncomputable abbrev deckNormalizer : Subgroup (Analytic.Aut H) :=
  Subgroup.normalizer (deckGroup : Set (Analytic.Aut H))

theorem descends_inv {u : Analytic.Aut H} (hu : Descends u) : Descends u⁻¹ := by
  obtain ⟨a, ha⟩ := hu
  refine ⟨a⁻¹, fun x => ?_⟩
  have h := ha (u⁻¹ x)
  have e : u (u⁻¹ x) = x := by
    change u (u.symm x) = x
    simp
  rw [e] at h
  change forgetful (u⁻¹ x) = a.symm (forgetful x)
  rw [h]
  simp

/-- A descending automorphism conjugates deck transformations to deck transformations. -/
theorem conj_mem_deck_of_descends {u : Analytic.Aut H} (hu : Descends u) {d : Analytic.Aut H}
    (hd : d ∈ deckGroup) : u * d * u⁻¹ ∈ deckGroup := by
  obtain ⟨a, ha⟩ := hu
  intro x
  have e : u (u⁻¹ x) = x := by
    change u (u.symm x) = x
    simp
  change forgetful (u (d (u⁻¹ x))) = forgetful x
  rw [ha, hd, ← ha, e]

theorem mem_deckNormalizer_of_descends {u : Analytic.Aut H} (hu : Descends u) :
    u ∈ deckNormalizer := by
  rw [Subgroup.mem_normalizer_iff]
  intro d
  refine ⟨conj_mem_deck_of_descends hu, fun hd => ?_⟩
  have := conj_mem_deck_of_descends (descends_inv hu) hd
  simpa [mul_assoc] using this

/-- An element of the normalizer maps fibers of the forgetful map into fibers. -/
theorem fiber_of_mem_deckNormalizer {g : Analytic.Aut H} (hg : g ∈ deckNormalizer)
    {x y : CoverCurve} (hxy : forgetful x = forgetful y) :
    forgetful (g x) = forgetful (g y) := by
  obtain ⟨i, rfl⟩ := exists_deck_of_fiber hxy.symm
  set d := diamond (rep i)
  have hd : g * d * g⁻¹ ∈ deckGroup :=
    (Subgroup.mem_normalizer_iff.mp hg d).mp (diamond_mem_deckGroup _)
  have h := hd (g x)
  have e : (g * d * g⁻¹) (g x) = g (d x) := by
    change g (d (g.symm (g x))) = g (d x)
    simp
  rw [e] at h
  exact h.symm

theorem descends_of_mem_deckNormalizer {g : Analytic.Aut H} (hg : g ∈ deckNormalizer) :
    Descends g := by
  refine descends_of_fiber_iff fun x y => ⟨fiber_of_mem_deckNormalizer hg, fun h => ?_⟩
  have := fiber_of_mem_deckNormalizer (Subgroup.inv_mem _ hg) h
  have e1 : g⁻¹ (g x) = x := by
    change g.symm (g x) = x
    simp
  have e2 : g⁻¹ (g y) = y := by
    change g.symm (g y) = y
    simp
  rwa [e1, e2] at this

/-- **The normalizer of the deck group is the group of descending automorphisms.** -/
theorem mem_deckNormalizer_iff {g : Analytic.Aut H} : g ∈ deckNormalizer ↔ Descends g :=
  ⟨descends_of_mem_deckNormalizer, mem_deckNormalizer_of_descends⟩

theorem card_deckNormalizer : Nat.card deckNormalizer = 12 := by
  rw [← card_descends_eq_twelve]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_deckNormalizer_iff)

/-- `[N_A(D) : D] = 4`. -/
theorem card_deckNormalizer_quotient :
    Nat.card (deckNormalizer ⧸ deckGroup.comap deckNormalizer.subtype) = 4 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (deckGroup.comap deckNormalizer.subtype)
  have hK : Nat.card (deckGroup.comap deckNormalizer.subtype) = 3 := by
    have e : (deckGroup.subgroupOf deckNormalizer) ≃* deckGroup :=
      Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer
    exact (Nat.card_congr e.toEquiv).trans card_deckGroup
  rw [card_deckNormalizer, hK] at h
  omega

/-- **`#Aut(X_Δ₃₇(37)) = 12 m` with `m ≡ 1 (mod 3)`.** -/
theorem card_coverAut_eq :
    ∃ m : ℕ, Nat.card (Analytic.Aut H) = 12 * m ∧ m % 3 = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hmod := Sylow.card_quotient_normalizer_modEq_card_quotient (p := 3) (n := 1)
    (H := deckGroup) (by rw [card_deckGroup]; norm_num)
  rw [card_deckNormalizer_quotient] at hmod
  have hA := Subgroup.card_eq_card_quotient_mul_card_subgroup deckGroup
  rw [card_deckGroup] at hA
  have hdvd : 12 ∣ Nat.card (Analytic.Aut H) :=
    card_deckNormalizer ▸ Subgroup.card_subgroup_dvd_card deckNormalizer
  set q := Nat.card (Analytic.Aut H ⧸ deckGroup)
  have hq : q % 3 = 1 := by
    have := hmod.symm
    unfold Nat.ModEq at this
    omega
  refine ⟨q / 4, ?_, ?_⟩ <;> omega

/-- **Hurwitz**: `#Aut(X_Δ₃₇(37)) ≤ 84 (4 - 1) = 252`. -/
theorem card_coverAut_le : Nat.card (Analytic.Aut H) ≤ 252 := by
  let e := MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ e.symm.injective
  rw [Nat.card_congr e]
  have h := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero
    (F := CoverField) MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [coverField_genus]; decide)
  simpa only [coverField_genus] using h

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 48, 84, 120, 156, 192, 228}`.** -/
theorem card_coverAut_mem :
    Nat.card (Analytic.Aut H) ∈ ({12, 48, 84, 120, 156, 192, 228} : Finset ℕ) := by
  obtain ⟨m, hm, hm3⟩ := card_coverAut_eq
  have hle := card_coverAut_le
  have h12 := twelve_le_card_delta37_aut
  change 12 ≤ Nat.card (Analytic.Aut H) at h12
  rw [hm] at hle h12 ⊢
  have : m ≤ 21 := by omega
  interval_cases m <;> simp_all

/-- `3 ∤ #A / 3`: the `3`-part of `#A` is `3`. -/
theorem not_nine_dvd_card : ¬ 9 ∣ Nat.card (Analytic.Aut H) := by
  obtain ⟨m, hm, hm3⟩ := card_coverAut_eq
  rw [hm]
  omega

/-- A `3`-subgroup of `Aut(X_Δ₃₇(37))` has order at most three. -/
theorem card_le_three_of_isPGroup {K : Subgroup (Analytic.Aut H)} (hK : IsPGroup 3 K) :
    Nat.card K ≤ 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK
  have hdvd : 3 ^ k ∣ Nat.card (Analytic.Aut H) := hk ▸ Subgroup.card_subgroup_dvd_card K
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> simp_all
  · exfalso
    apply not_nine_dvd_card
    exact (pow_dvd_pow 3 h).trans hdvd

/-- **Every element of order three is conjugate to a nontrivial deck transformation.** -/
theorem exists_conj_mem_deck {v : Analytic.Aut H} (hv : orderOf v = 3) :
    ∃ c : Analytic.Aut H, ∃ s ∈ deckGroup, s ≠ 1 ∧ v = c * s * c⁻¹ := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hK : IsPGroup 3 (Subgroup.zpowers v) := by
    refine IsPGroup.iff_card.mpr ⟨1, ?_⟩
    rw [Nat.card_zpowers, hv]; norm_num
  have hD : IsPGroup 3 deckGroup := IsPGroup.iff_card.mpr ⟨1, by rw [card_deckGroup]; norm_num⟩
  obtain ⟨Q₁, hQ₁⟩ := hK.exists_le_sylow
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_le_sylow
  have hQ₀D : (Q₀ : Subgroup (Analytic.Aut H)) = deckGroup := by
    symm
    apply Subgroup.eq_of_le_of_card_ge hQ₀
    rw [card_deckGroup]
    exact card_le_three_of_isPGroup Q₀.isPGroup
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Analytic.Aut H) Q₀ Q₁
  have hvQ : v ∈ (Q₁ : Subgroup (Analytic.Aut H)) := hQ₁ (Subgroup.mem_zpowers v)
  rw [← hc, Sylow.coe_subgroup_smul, hQ₀D] at hvQ
  obtain ⟨s, hs, hsv⟩ := Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.mp hvQ
  refine ⟨c, s, hs, ?_, ?_⟩
  · rintro rfl
    have : v = 1 := by rw [← hsv]; simp
    rw [this, orderOf_one] at hv
    norm_num at hv
  · rw [← hsv]
    rfl

/-- **Every automorphism of order three of `X_Δ₃₇(37)` is fixed-point free.** -/
theorem fixedPointFree_of_orderOf_eq_three {v : Analytic.Aut H} (hv : orderOf v = 3)
    (x : CoverCurve) : v x ≠ x := by
  obtain ⟨c, s, hs, hs1, rfl⟩ := exists_conj_mem_deck hv
  intro hx
  apply hs1
  refine deck_eq_one_of_apply_eq hs (x := c⁻¹ x) ?_
  have e := congrArg (fun t => c⁻¹ t) hx
  change c.symm (c (s (c.symm x))) = c.symm x at e
  simpa using e

/-- **`#Aut(X_Δ₃₇(37)) = 12` if and only if every automorphism of order three is a deck
transformation**, i.e. iff the Sylow `3`-subgroup `D` is normal. -/
theorem card_eq_twelve_iff_orderThree_mem_deck :
    Nat.card (Analytic.Aut (gammaDelta 37 delta37)) = 12 ↔
      ∀ v : Analytic.Aut H, orderOf v = 3 → v ∈ deckGroup := by
  rw [card_delta37_aut_eq_twelve_iff_fpf]
  exact ⟨fun h v hv => h v hv (fixedPointFree_of_orderOf_eq_three hv),
    fun h v hv _ => h v hv⟩

end Level37
end Paper60

#print axioms Paper60.Level37.mem_deckNormalizer_iff
#print axioms Paper60.Level37.card_deckNormalizer
#print axioms Paper60.Level37.card_coverAut_eq
#print axioms Paper60.Level37.card_coverAut_le
#print axioms Paper60.Level37.card_coverAut_mem
#print axioms Paper60.Level37.exists_conj_mem_deck
#print axioms Paper60.Level37.fixedPointFree_of_orderOf_eq_three
#print axioms Paper60.Level37.card_eq_twelve_iff_orderThree_mem_deck
