import Paper60.Exceptional37Work.CoverLefschetz

/-! # `X_Δ₃₇(37)`: `#Aut ≠ 48`

Let `A = Aut(X_Δ₃₇(37))` and suppose `#A = 48`.

* `pow_four_commute_deck`: if `g⁸ = 1` then `g⁴` commutes with the deck group `D`.  The four
  Sylow `3`-subgroups are permuted by `g` through a permutation of order dividing `8` of a
  four-element set, so `g⁴` normalizes every Sylow `3`-subgroup; and an element normalizing every
  Sylow `3`-subgroup centralizes `D`, since otherwise a nontrivial element of `D` would normalize
  every Sylow `3`-subgroup and all elements of order three would lie in `D`.
* `card_coverAut_ne_48`: the signature `(0; 2, 4, 8)` gives an element `g` of order `8` with a
  fixed point (`exists_orderOf_eight_fixed`).  With `a = #Fix(g)`, `b = #Fix(g²) - a`,
  `c = #Fix(g⁴) - #Fix(g²)`, Riemann–Hurwitz for `⟨g⟩` reads `7a + 3b + c = 22 - 16γ`; `g` acts
  on `Fix(g²) \ Fix(g)` as an involution without fixed points and `g²` on `Fix(g⁴) \ Fix(g²)`
  likewise, so `b` and `c` are even, and `c ≠ 2` (a permutation of two points squares to the
  identity).  Finally `D` acts freely on `Fix(g⁴)` (as `g⁴` commutes with `D`), so
  `3 ∣ a + b + c`.  These conditions are incompatible.
-/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface
open scoped Pointwise

section GroupTheory

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem exists_sylow_deck :
    ∃ D₀ : Sylow 3 (Analytic.Aut H), (D₀ : Subgroup (Analytic.Aut H)) = deckGroup := by
  have hD : IsPGroup 3 deckGroup := IsPGroup.iff_card.mpr ⟨1, by rw [card_deckGroup]; norm_num⟩
  obtain ⟨Q₀, hQ₀⟩ := hD.exists_le_sylow
  refine ⟨Q₀, ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge hQ₀
  rw [card_deckGroup]
  exact card_le_three_of_isPGroup Q₀.isPGroup

theorem card_sylow_three (h48 : Nat.card (Analytic.Aut H) = 48) :
    Nat.card (Sylow 3 (Analytic.Aut H)) = 4 := by
  obtain ⟨D₀, hD₀⟩ := exists_sylow_deck
  rw [Sylow.card_eq_index_normalizer D₀]
  have h := Subgroup.index_mul_card (Subgroup.normalizer ((D₀ : Subgroup (Analytic.Aut H)) :
    Set (Analytic.Aut H)))
  have hS : (D₀ : Set (Analytic.Aut H)) = ((deckGroup : Subgroup (Analytic.Aut H)) :
      Set (Analytic.Aut H)) := by rw [← hD₀]; rfl
  rw [hD₀] at h
  rw [hS]
  have h12 := card_deckNormalizer
  change Nat.card (Subgroup.normalizer (deckGroup : Set (Analytic.Aut H))) = 12 at h12
  rw [h12, h48] at h
  omega

theorem perm_four_pow_four : ∀ τ : Equiv.Perm (Fin 4), τ ^ 8 = 1 → τ ^ 4 = 1 := by
  decide +kernel

/-- An element normalizing every Sylow `3`-subgroup. -/
def NormalizesSylow (x : Analytic.Aut H) : Prop := ∀ P : Sylow 3 (Analytic.Aut H), x • P = P

theorem normalizesSylow_mul {x y : Analytic.Aut H} (hx : NormalizesSylow x)
    (hy : NormalizesSylow y) : NormalizesSylow (x * y) := fun P ↦ by rw [mul_smul, hy, hx]

theorem normalizesSylow_inv {x : Analytic.Aut H} (hx : NormalizesSylow x) :
    NormalizesSylow x⁻¹ := fun P ↦ by
  conv_lhs => rw [← hx P]
  rw [inv_smul_smul]

theorem normalizesSylow_conj {x : Analytic.Aut H} (hx : NormalizesSylow x) (c : Analytic.Aut H) :
    NormalizesSylow (c * x * c⁻¹) := fun P ↦ by
  rw [mul_smul, mul_smul, hx, smul_inv_smul]

theorem normalizesSylow_pow {x : Analytic.Aut H} (hx : NormalizesSylow x) (n : ℕ) :
    NormalizesSylow (x ^ n) := by
  induction n with
  | zero => intro P; rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ]; exact normalizesSylow_mul ih hx

theorem mem_deckNormalizer_of_normalizesSylow {x : Analytic.Aut H} (hx : NormalizesSylow x) :
    x ∈ deckNormalizer := by
  obtain ⟨D₀, hD₀⟩ := exists_sylow_deck
  have := Sylow.smul_eq_iff_mem_normalizer.mp (hx D₀)
  have hS : (D₀ : Set (Analytic.Aut H)) = ((deckGroup : Subgroup (Analytic.Aut H)) :
      Set (Analytic.Aut H)) := by rw [← hD₀]; rfl
  rwa [hS] at this

/-- `g⁴` normalizes every Sylow `3`-subgroup when `#A = 48` and `g⁸ = 1`. -/
theorem normalizesSylow_pow_four (h48 : Nat.card (Analytic.Aut H) = 48) (g : Analytic.Aut H)
    (hg : g ^ 8 = 1) : NormalizesSylow (g ^ 4) := by
  classical
  have hc := card_sylow_three h48
  have : Fintype (Sylow 3 (Analytic.Aut H)) := Fintype.ofFinite _
  have hc' : Fintype.card (Sylow 3 (Analytic.Aut H)) = 4 := by
    rw [← Nat.card_eq_fintype_card, hc]
  let e : Sylow 3 (Analytic.Aut H) ≃ Fin 4 := Fintype.equivFinOfCardEq hc'
  let φ : Analytic.Aut H →* Equiv.Perm (Fin 4) :=
    (e.permCongrHom : Equiv.Perm _ ≃* Equiv.Perm (Fin 4)).toMonoidHom.comp
      (MulAction.toPermHom (Analytic.Aut H) (Sylow 3 (Analytic.Aut H)))
  have hφ8 : φ g ^ 8 = 1 := by rw [← map_pow, hg, map_one]
  have hφ4 : φ (g ^ 4) = 1 := by rw [map_pow]; exact perm_four_pow_four _ hφ8
  intro P
  have h1 : (MulAction.toPermHom (Analytic.Aut H) (Sylow 3 (Analytic.Aut H))) (g ^ 4) = 1 := by
    have : (e.permCongrHom : Equiv.Perm _ ≃* Equiv.Perm (Fin 4))
        ((MulAction.toPermHom (Analytic.Aut H) (Sylow 3 (Analytic.Aut H))) (g ^ 4)) = 1 := hφ4
    rwa [map_eq_one_iff _ (MulEquiv.injective _)] at this
  have h2 := congrArg (fun π : Equiv.Perm (Sylow 3 (Analytic.Aut H)) ↦ π P) h1
  simpa using h2

theorem pow_apply_descends {v : Analytic.Aut H} {a : Analytic.Aut (gammaDelta 37 ⊤)}
    (ha : ∀ x, forgetful (v x) = a (forgetful x)) (n : ℕ) (x : CoverCurve) :
    forgetful ((v ^ n) x) = (a ^ n) (forgetful x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply', ha, ih, pow_succ']
    rfl

/-- **A descending automorphism of order three is a deck transformation** (`#Aut X₀(37) = 4`). -/
theorem mem_deckGroup_of_mem_deckNormalizer {v : Analytic.Aut H} (hv : v ∈ deckNormalizer)
    (h3 : orderOf v = 3) : v ∈ deckGroup := by
  obtain ⟨a, ha⟩ := mem_deckNormalizer_iff.mp hv
  have hv3 : v ^ 3 = 1 := by rw [← h3]; exact pow_orderOf_eq_one v
  have ha3 : ∀ y, (a ^ 3) y = y := by
    intro y
    obtain ⟨x, rfl⟩ := forgetful.surjective y
    have := pow_apply_descends ha 3 x
    rw [hv3] at this
    exact this.symm
  have ha4 : a ^ 4 = 1 := by
    rw [← card_gamma0_37_aut]
    exact pow_card_eq_one'
  have ha1 : ∀ y, a y = y := by
    intro y
    have h := congrArg (fun b : Analytic.Aut (gammaDelta 37 ⊤) ↦ b y) ha4
    rw [pow_succ'] at h
    change a ((a ^ 3) y) = y at h
    rwa [ha3] at h
  intro x
  rw [ha, ha1]

theorem orderOf_eq_three_of_mem_deck {u : Analytic.Aut H} (hu : u ∈ deckGroup) (hu1 : u ≠ 1) :
    orderOf u = 3 := by
  have hdvd : orderOf u ∣ 3 := by
    rw [← card_deckGroup]
    exact Subgroup.orderOf_dvd_natCard _ hu
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hu1
  · exact h

/-- **If `#A = 48` and `g⁸ = 1`, then `g⁴` commutes with every deck transformation.** -/
theorem pow_four_commute_deck (h48 : Nat.card (Analytic.Aut H) = 48) (g : Analytic.Aut H)
    (hg : g ^ 8 = 1) {d : Analytic.Aut H} (hd : d ∈ deckGroup) : g ^ 4 * d = d * g ^ 4 := by
  set t := g ^ 4 with htdef
  have ht := normalizesSylow_pow_four h48 g hg
  have htN := mem_deckNormalizer_of_normalizesSylow ht
  set u := t * d * t⁻¹ * d⁻¹ with hudef
  have hudeck : u ∈ deckGroup :=
    mul_mem ((Subgroup.mem_normalizer_iff.mp htN d).mp hd) (inv_mem hd)
  have hunorm : NormalizesSylow u := by
    have e : u = t * (d * t⁻¹ * d⁻¹) := by rw [hudef]; group
    rw [e]
    exact normalizesSylow_mul ht (normalizesSylow_conj (normalizesSylow_inv ht) d)
  by_contra hne
  have hu1 : u ≠ 1 := by
    intro h1
    apply hne
    rw [hudef, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hu3 := orderOf_eq_three_of_mem_deck hudeck hu1
  -- every element of order three lies in `D`
  have hall : ∀ v : Analytic.Aut H, orderOf v = 3 → v ∈ deckGroup := by
    intro v hv
    obtain ⟨c, s, hs, hs1, rfl⟩ := exists_conj_mem_deck hv
    have hzp : Subgroup.zpowers u = deckGroup := by
      apply Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr hudeck)
      rw [card_deckGroup, Nat.card_zpowers, hu3]
    have hsu : s ∈ Subgroup.zpowers u := hzp ▸ hs
    have hfin : IsOfFinOrder u := by rw [← orderOf_pos_iff, hu3]; norm_num
    obtain ⟨n, hn⟩ := (hfin.mem_powers_iff_mem_zpowers).mpr hsu
    have hsN : NormalizesSylow s := hn ▸ normalizesSylow_pow hunorm n
    exact mem_deckGroup_of_mem_deckNormalizer
      (mem_deckNormalizer_of_normalizesSylow (normalizesSylow_conj hsN c)) hv
  have h12 := card_eq_twelve_iff_orderThree_mem_deck.mpr hall
  change Nat.card (Analytic.Aut H) = 12 at h12
  omega

end GroupTheory

section Counting

theorem iterate_restrict_val (u : Analytic.Aut H) (S : Set CoverCurve)
    (hmap : ∀ x ∈ S, u x ∈ S) (k : ℕ) (y : S) :
    (((fun z : S ↦ (⟨u z, hmap z z.2⟩ : S))^[k] y : S) : CoverCurve) = (u ^ k) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, mul_apply']

/-- **Fixed points of a `p`-power-periodic permutation of a finite set** (mod `p`). -/
theorem ncard_modEq_fix (p n : ℕ) [Fact p.Prime] (u : Analytic.Aut H) (S : Set CoverCurve)
    (hS : S.Finite) (hmap : ∀ x ∈ S, u x ∈ S) (hper : ∀ x ∈ S, (u ^ (p ^ n)) x = x) :
    S.ncard ≡ {x | x ∈ S ∧ u x = x}.ncard [MOD p] := by
  classical
  have : Fintype S := hS.fintype
  let f : S → S := fun z ↦ ⟨u z, hmap z z.2⟩
  have hf : f^[p ^ n] = id := by
    funext y
    apply Subtype.ext
    rw [iterate_restrict_val u S hmap, hper y y.2]
    rfl
  have h := Equiv.Perm.card_fixedPoints_modEq (f := f) hf
  have h1 : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h2 : Fintype.card (Function.fixedPoints f) = {x | x ∈ S ∧ u x = x}.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨y.1.1, y.1.2, congrArg Subtype.val y.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [h1, h2] at h

theorem fix_finite {u : Analytic.Aut H} {m : ℕ} (hu : orderOf u = m) (hm : 1 < m) :
    {x : CoverCurve | u x = x}.Finite :=
  finite_fix_of_ne_one fun h ↦ by rw [h, orderOf_one] at hu; omega

/-- **`#Aut(X_Δ₃₇(37)) ≠ 48`.** -/
theorem card_coverAut_ne_48 : Nat.card (Analytic.Aut H) ≠ 48 := by
  intro h48
  obtain ⟨g, hg, x₀, hx₀⟩ := exists_orderOf_eight_fixed h48
  have hg8 : g ^ 8 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  obtain ⟨γ, hL⟩ := lefschetz_cyclic_eight g hg
  -- the three fixed-point sets
  set A1 := {x : CoverCurve | g x = x} with hA1
  set A2 := {x : CoverCurve | (g ^ 2) x = x} with hA2
  set A4 := {x : CoverCurve | (g ^ 4) x = x} with hA4
  have hfin1 : A1.Finite := fix_finite hg (by norm_num)
  have hfin2 : A2.Finite := fix_finite (m := 4) (by rw [orderOf_pow' g (by norm_num), hg]; rfl)
    (by norm_num)
  have hfin4 : A4.Finite := fix_finite (m := 2) (by rw [orderOf_pow' g (by norm_num), hg]; rfl)
    (by norm_num)
  have hginv : ∀ z, g⁻¹ (g z) = z := fun z ↦ by rw [← mul_apply', inv_mul_cancel]; rfl
  have h12 : A1 ⊆ A2 := fix_subset_fix_pow g 2
  have h24 : A2 ⊆ A4 := by
    intro x hx
    have := pow_apply_of_apply_eq (u := g ^ 2) hx 2
    rwa [← pow_mul] at this
  have hc1 : fixCount g = A1.ncard := rfl
  have hc2 : fixCount (g ^ 2) = A2.ncard := rfl
  have hc4 : fixCount (g ^ 4) = A4.ncard := rfl
  have ha : 1 ≤ A1.ncard := by
    rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero hfin1]
    exact Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀⟩
  have hle12 : A1.ncard ≤ A2.ncard := Set.ncard_le_ncard h12 hfin2
  have hle24 : A2.ncard ≤ A4.ncard := Set.ncard_le_ncard h24 hfin4
  -- parity of `#Fix(g²) - #Fix(g)`
  have hp1 : A2.ncard ≡ A1.ncard [MOD 2] := by
    have := ncard_modEq_fix 2 1 g A2 hfin2
      (fun x hx ↦ by
        change (g ^ 2) (g x) = g x
        rw [← mul_apply', ← pow_succ, pow_succ', mul_apply', hx])
      (fun x hx ↦ by rw [pow_one]; exact hx)
    have hs : {x | x ∈ A2 ∧ g x = x} = A1 := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h12 h, h⟩⟩
    rwa [hs] at this
  -- parity of `#Fix(g⁴) - #Fix(g²)`
  have hp2 : A4.ncard ≡ A2.ncard [MOD 2] := by
    have := ncard_modEq_fix 2 1 (g ^ 2) A4 hfin4
      (fun x hx ↦ by
        change (g ^ 4) ((g ^ 2) x) = (g ^ 2) x
        rw [← mul_apply', ← pow_add, show 4 + 2 = 2 + 4 by rfl, pow_add, mul_apply', hx])
      (fun x hx ↦ by rw [pow_one, ← pow_mul]; exact hx)
    have hs : {x | x ∈ A4 ∧ (g ^ 2) x = x} = A2 := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h24 h, h⟩⟩
    rwa [hs] at this
  -- `#(Fix(g⁴) \ Fix(g²)) ≠ 2`
  have hne2 : A4.ncard ≠ A2.ncard + 2 := by
    intro h2
    have hC : (A4 \ A2).ncard = 2 := by
      rw [Set.ncard_sdiff h24 hfin2]; omega
    obtain ⟨p, q, hpq, hC'⟩ := Set.ncard_eq_two.mp hC
    have hmapC : ∀ y ∈ A4 \ A2, g y ∈ A4 \ A2 := by
      intro y hy
      refine ⟨?_, fun h ↦ hy.2 ?_⟩
      · change (g ^ 4) (g y) = g y
        rw [← mul_apply', ← pow_succ, pow_succ', mul_apply', hy.1]
      · change (g ^ 2) y = y
        have h' : g ((g ^ 2) y) = g y := by
          rw [← mul_apply', ← pow_succ', pow_succ, mul_apply']; exact h
        have h'' := congrArg (fun z ↦ g⁻¹ z) h'
        simp only [hginv] at h''
        exact h''
    have hmove : ∀ y ∈ A4 \ A2, g y ≠ y := fun y hy h ↦ hy.2 (pow_apply_of_apply_eq h 2)
    have hp : p ∈ A4 \ A2 := hC' ▸ Or.inl rfl
    have hq : q ∈ A4 \ A2 := hC' ▸ Or.inr rfl
    have hgp : g p = q := by
      have := hmapC p hp
      rw [hC'] at this
      rcases this with h | h
      · exact absurd h (hmove p hp)
      · exact h
    have hgq : g q = p := by
      have := hmapC q hq
      rw [hC'] at this
      rcases this with h | h
      · exact h
      · exact absurd h (hmove q hq)
    apply hp.2
    change (g ^ 2) p = p
    rw [pow_two, mul_apply', hgp, hgq]
  -- `3 ∣ #Fix(g⁴)`: the deck group acts freely on `Fix(g⁴)`
  have hp3 : A4.ncard ≡ 0 [MOD 3] := by
    have hbot : deckGroup ≠ ⊥ := fun h ↦ by
      have := card_deckGroup
      rw [h, Subgroup.card_bot] at this
      norm_num at this
    obtain ⟨⟨d, hd⟩, hd1'⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hbot
    have hd1 : d ≠ 1 := fun h ↦ hd1' (Subtype.ext h)
    have hd3 := orderOf_eq_three_of_mem_deck hd hd1
    have hcomm := pow_four_commute_deck h48 g hg8 hd
    have := ncard_modEq_fix 3 1 d A4 hfin4
      (fun x hx ↦ by
        change (g ^ 4) (d x) = d x
        rw [← mul_apply', hcomm, mul_apply', hx])
      (fun x _ ↦ by rw [pow_one, ← hd3, pow_orderOf_eq_one]; rfl)
    have hs : {x | x ∈ A4 ∧ d x = x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ ↦ fixedPointFree_of_orderOf_eq_three hd3 x
    rwa [hs, Set.ncard_empty] at this
  rw [hc1, hc2, hc4] at hL
  unfold Nat.ModEq at hp1 hp2 hp3
  have hγ : γ = 0 := by
    rcases Nat.eq_zero_or_pos γ with h | h
    · exact h
    · exfalso
      have : (6 : ℤ) ≥ 8 * (2 * (γ : ℤ) - 2) + 4 * 1 + 2 * 1 + 1 := by
        rw [hL]; push_cast; omega
      have : (γ : ℤ) ≥ 1 := by exact_mod_cast h
      omega
  subst hγ
  push_cast at hL
  omega

end Counting

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 120}`.** -/
theorem card_coverAut_mem_two :
    Nat.card (Analytic.Aut H) ∈ ({12, 120} : Finset ℕ) := by
  have h := card_coverAut_mem_three
  have h48 := card_coverAut_ne_48
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

end Level37
end Paper60

#print axioms Paper60.Level37.perm_four_pow_four
#print axioms Paper60.Level37.normalizesSylow_pow_four
#print axioms Paper60.Level37.mem_deckGroup_of_mem_deckNormalizer
#print axioms Paper60.Level37.pow_four_commute_deck
#print axioms Paper60.Level37.ncard_modEq_fix
#print axioms Paper60.Level37.card_coverAut_ne_48
#print axioms Paper60.Level37.card_coverAut_mem_two
