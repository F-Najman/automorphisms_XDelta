import Paper60.Exceptional37Work.CoverSylow

/-! # The Fricke lift inverts the deck group; `#Aut(X_Δ₃₇(37)) ∉ {84, 156, 228}`

* `normalizerAut_mul`: `g ↦ normalizerAut g` is multiplicative.
* `frickeLift_conj`: the lift `W` of the Fricke involution attached to `wP` satisfies
  `W d W⁻¹ = d⁻¹` for every deck transformation `d`.  (For `γ ∈ Γ₀(37)`, `wP γ wP⁻¹ = γ'` with
  `γ' γ ∈ Γ_Δ`, since the lower right entries are `a` and `d` with `ad ≡ 1 (mod 37)`.)
* `not_card_eq_twelve_mul_prime`: if `#A = 12 p` with `p` prime, `p ∤ 12` and no divisor `> 1` of
  `12` congruent to `1` mod `p`, then the Sylow `p`-subgroup `⟨π⟩` is normal; the conjugation
  action on it is abelian, so `W d W⁻¹ d⁻¹ = d⁻²` centralizes `π`, hence so does `d`, and `π`
  normalizes the deck group, which has normalizer of order `12`.  Contradiction.
* `card_coverAut_mem'`: `#A ∈ {12, 48, 120, 192}`. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

theorem normalizerAut_mul (a b : Subgroup.normalizer (HR : Set PSL(2, ℝ))) :
    Analytic.normalizerAut (H := H) (a * b) =
      Analytic.normalizerAut (H := H) a * Analytic.normalizerAut (H := H) b := by
  apply Diffeomorph.ext
  intro x
  have ha := Subgroup.conjAct_pointwise_smul_eq_self a.2
  have hb := Subgroup.conjAct_pointwise_smul_eq_self b.2
  have hab := Subgroup.conjAct_pointwise_smul_eq_self (a * b).2
  change Subgroup.compactifiedQuotientConj hab x =
    Subgroup.compactifiedQuotientConj ha (Subgroup.compactifiedQuotientConj hb x)
  rw [← Subgroup.compactifiedQuotientConj_comp hb ha]
  rfl

theorem normalizerAut_one :
    Analytic.normalizerAut (H := H) (1 : Subgroup.normalizer (HR : Set PSL(2, ℝ))) = 1 := by
  have h := normalizerAut_mul (1 : Subgroup.normalizer (HR : Set PSL(2, ℝ))) 1
  rw [mul_one] at h
  have h' : Analytic.normalizerAut (H := H) 1 * Analytic.normalizerAut (H := H) 1 =
      Analytic.normalizerAut (H := H) 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel h'

theorem diamond_mul (g k : GR) : diamond (g * k) = diamond g * diamond k := by
  unfold diamond
  rw [← normalizerAut_mul]
  rfl

theorem diamond_inv (g : GR) : diamond g⁻¹ = (diamond g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← diamond_mul, inv_mul_cancel]
  unfold diamond
  exact normalizerAut_one

/-- The lift of the Fricke involution attached to `wP`. -/
noncomputable def frickeLift : Analytic.Aut H :=
  Analytic.normalizerAut (H := H) ⟨Fricke37.wP, wP_mem_normalizer_H⟩

theorem wP_inv : Fricke37.wP⁻¹ = Fricke37.wP := inv_eq_of_mul_eq_one_right Fricke37.wP_mul_self

theorem frickeLift_mul_diamond (g : GR) :
    frickeLift * diamond g = diamond g⁻¹ * frickeLift := by
  unfold frickeLift diamond
  rw [← normalizerAut_mul, ← normalizerAut_mul]
  apply (Analytic.normalizerAut_eq_iff H).mpr
  rw [QuotientGroup.eq]
  change (Fricke37.wP * (g : PSL(2, ℝ)))⁻¹ * ((g : PSL(2, ℝ))⁻¹ * Fricke37.wP) ∈ HR
  obtain ⟨γ, hγ, hγg⟩ := Subgroup.mem_map.mp g.2
  rw [G_eq] at hγ
  have h1 : (((γ 1 0 : ℤ) : ZMod 37)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mp h1
  obtain ⟨γ', hγ'1, hγ'11, hγ'⟩ := conj_wSL' γ c (by exact_mod_cast hc)
  have hconj : sl2zToPSL2R γ' = Fricke37.wP * sl2zToPSL2R γ * Fricke37.wP⁻¹ := by
    rw [sl2zToPSL2R_apply, sl2zToPSL2R_apply, ← hγ']
    unfold Fricke37.wP
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  have hmem : γ' * γ ∈ H := by
    refine mem_gammaDelta_iff.mpr ⟨mul_mem (CongruenceSubgroup.Gamma0_mem.mpr ?_) hγ, 1,
      one_mem _, ?_⟩
    · rw [hγ'1]; push_cast
      rw [show (37 : ZMod 37) = 0 from by decide]; simp
    · have hdetZ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.det_coe
        rwa [Matrix.det_fin_two] at this
      have e : ((γ' * γ : SL(2, ℤ)) 1 1 : ℤ) = γ' 1 0 * γ 0 1 + γ' 1 1 * γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e, hγ'1, hγ'11]
      have hc' : γ 1 0 = 37 * c := by exact_mod_cast hc
      have : γ 0 0 * γ 1 1 = 1 + γ 0 1 * (37 * c) := by rw [hc'] at hdetZ; linarith
      push_cast
      rw [show (37 : ZMod 37) = 0 from by decide]
      have h2 := congrArg (Int.cast : ℤ → ZMod 37) this
      push_cast at h2
      rw [show (37 : ZMod 37) = 0 from by decide] at h2
      simp only [zero_mul, mul_zero, zero_add, add_zero] at h2 ⊢
      rw [h2]
  have e : (Fricke37.wP * (g : PSL(2, ℝ)))⁻¹ * ((g : PSL(2, ℝ))⁻¹ * Fricke37.wP) =
      (sl2zToPSL2R (γ' * γ))⁻¹ := by
    rw [map_mul, hconj, hγg]
    simp only [mul_inv_rev, wP_inv, inv_inv]
    group
  rw [e]
  exact inv_mem (Subgroup.mem_map_of_mem _ hmem)

/-- Every deck transformation is a diamond automorphism. -/
theorem exists_diamond_of_mem_deck {d : Analytic.Aut H} (hd : d ∈ deckGroup) :
    ∃ g : GR, d = diamond g := by
  obtain ⟨x₀⟩ : Nonempty CoverCurve := ⟨forgetful.surjective.hasRightInverse.choose
    (Classical.arbitrary BaseCurve)⟩
  obtain ⟨i, hi⟩ := exists_deck_of_fiber (hd x₀)
  exact ⟨rep i, lift_eq_of_apply_eq (a := 1) hd (diamond_over' _) x₀ hi⟩

/-- **The Fricke lift inverts the deck group.** -/
theorem frickeLift_conj {d : Analytic.Aut H} (hd : d ∈ deckGroup) :
    frickeLift * d * frickeLift⁻¹ = d⁻¹ := by
  obtain ⟨g, rfl⟩ := exists_diamond_of_mem_deck hd
  rw [frickeLift_mul_diamond, mul_inv_cancel_right, diamond_inv]

theorem pow_three_of_mem_deck {d : Analytic.Aut H} (hd : d ∈ deckGroup) : d ^ 3 = 1 := by
  have h : (⟨d, hd⟩ : deckGroup) ^ Nat.card deckGroup = 1 := pow_card_eq_one'
  rw [card_deckGroup] at h
  exact congrArg Subtype.val h

/-- **`#Aut(X_Δ₃₇(37)) ≠ 12 p`** for a prime `p ∤ 12` such that `1` is the only divisor of `12`
congruent to `1` modulo `p`. -/
theorem not_card_eq_twelve_mul_prime {p : ℕ} (hp : p.Prime) (hp12 : ¬ p ∣ 12)
    (hdiv : ∀ k, k ∣ 12 → k % p = 1 → k = 1)
    (hcard : Nat.card (Analytic.Aut H) = 12 * p) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p (Analytic.Aut H)) := inferInstance
  -- `#P = p`
  have hPcard : Nat.card P = p := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hdvd := Subgroup.card_subgroup_dvd_card (P : Subgroup (Analytic.Aut H))
    rw [hcard] at hdvd
    change Nat.card P ∣ 12 * p at hdvd
    rw [hk] at hdvd
    have hp1 : p ^ 1 ∣ Nat.card P :=
      P.pow_dvd_card_of_pow_dvd_card (by rw [hcard, pow_one]; exact dvd_mul_left _ _)
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [hk] at hp1; simp at hp1; exact absurd hp1 hp.one_lt.ne'
      · rw [hk, pow_one]
    · exfalso
      have : p ^ 2 ∣ 12 * p := (pow_dvd_pow p h).trans hdvd
      rw [pow_two] at this
      exact hp12 (Nat.dvd_of_mul_dvd_mul_right hp.pos this)
  have hindex : (P : Subgroup (Analytic.Aut H)).index = 12 := by
    have := (P : Subgroup (Analytic.Aut H)).card_mul_index
    rw [hPcard, hcard] at this
    have hp0 := hp.pos
    nlinarith
  -- the Sylow subgroup is unique, hence normal
  have hn1 : Nat.card (Sylow p (Analytic.Aut H)) = 1 := by
    have h1 := card_sylow_modEq_one (p := p) (G := Analytic.Aut H)
    have h2 := P.card_dvd_index
    rw [hindex] at h2
    apply hdiv _ h2
    rw [Nat.ModEq] at h1
    rw [h1]
    exact Nat.mod_eq_of_lt hp.one_lt
  haveI : Subsingleton (Sylow p (Analytic.Aut H)) :=
    (Nat.card_eq_one_iff_unique.mp hn1).1
  have hPn : (P : Subgroup (Analytic.Aut H)).Normal := P.normal_of_subsingleton
  -- a generator
  have hcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  obtain ⟨⟨π, hπP⟩, hπ⟩ := hcyc.exists_generator
  have hπord : orderOf π = p := by
    rw [← hPcard, ← orderOf_eq_card_of_forall_mem_zpowers hπ, Subgroup.orderOf_mk]
  have hconj : ∀ x : Analytic.Aut H, ∃ k : ℤ, x * π * x⁻¹ = π ^ k := by
    intro x
    have hm : x * π * x⁻¹ ∈ (P : Subgroup (Analytic.Aut H)) := hPn.conj_mem π hπP x
    obtain ⟨k, hk⟩ := hπ ⟨_, hm⟩
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this.symm
  have conj_zpow : ∀ (x : Analytic.Aut H) (k : ℤ), x * π ^ k * x⁻¹ = (x * π * x⁻¹) ^ k := by
    intro x k
    exact map_zpow (MulAut.conj x) π k
  -- every deck transformation commutes with `π`
  have hcomm : ∀ d ∈ deckGroup, d * π = π * d := by
    intro d hd
    set W := frickeLift
    obtain ⟨k, hk⟩ := hconj W
    obtain ⟨l, hl⟩ := hconj d
    have e1 : (W * d) * π * (W * d)⁻¹ = π ^ (k * l) := by
      calc (W * d) * π * (W * d)⁻¹ = W * (d * π * d⁻¹) * W⁻¹ := by group
        _ = W * π ^ l * W⁻¹ := by rw [hl]
        _ = π ^ (k * l) := by rw [conj_zpow, hk, ← zpow_mul]
    have e2 : (d * W) * π * (d * W)⁻¹ = π ^ (k * l) := by
      calc (d * W) * π * (d * W)⁻¹ = d * (W * π * W⁻¹) * d⁻¹ := by group
        _ = d * π ^ k * d⁻¹ := by rw [hk]
        _ = π ^ (k * l) := by rw [conj_zpow, hl, ← zpow_mul, mul_comm]
    -- `(d W)⁻¹ (W d) = d²` commutes with `π`
    have hWd : W⁻¹ * d⁻¹ * W = d := by
      have := frickeLift_conj hd
      calc W⁻¹ * d⁻¹ * W = W⁻¹ * (W * d * W⁻¹) * W := by rw [this]
        _ = d := by group
    have hc : (d * W)⁻¹ * (W * d) = d * d := by
      calc (d * W)⁻¹ * (W * d) = (W⁻¹ * d⁻¹ * W) * d := by group
        _ = d * d := by rw [hWd]
    have hsq : (d * d) * π = π * (d * d) := by
      rw [← hc]
      have : (W * d) * π * (W * d)⁻¹ = (d * W) * π * (d * W)⁻¹ := by rw [e1, e2]
      calc (d * W)⁻¹ * (W * d) * π
          = (d * W)⁻¹ * ((W * d) * π * (W * d)⁻¹) * (W * d) := by group
        _ = (d * W)⁻¹ * ((d * W) * π * (d * W)⁻¹) * (W * d) := by rw [this]
        _ = π * ((d * W)⁻¹ * (W * d)) := by group
    have h3 := pow_three_of_mem_deck hd
    have hd4 : d = (d * d) * (d * d) := by
      calc d = d ^ 3 * d := by rw [h3, one_mul]
        _ = (d * d) * (d * d) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hd4]
    calc (d * d) * (d * d) * π = (d * d) * ((d * d) * π) := by group
      _ = (d * d) * (π * (d * d)) := by rw [hsq]
      _ = ((d * d) * π) * (d * d) := by group
      _ = (π * (d * d)) * (d * d) := by rw [hsq]
      _ = π * ((d * d) * (d * d)) := by group
  -- so `π` normalizes the deck group
  have hπN : π ∈ deckNormalizer := by
    rw [Subgroup.mem_normalizer_iff]
    intro d
    have e : ∀ d : Analytic.Aut H, d ∈ deckGroup → π * d * π⁻¹ = d := by
      intro d hd
      rw [← hcomm d hd]
      group
    constructor
    · intro hd; rw [e d hd]; exact hd
    · intro hd
      have e' : π⁻¹ * (π * d * π⁻¹) * π = π * d * π⁻¹ := by
        have hc := hcomm _ hd
        calc π⁻¹ * (π * d * π⁻¹) * π = π⁻¹ * ((π * d * π⁻¹) * π) := by group
          _ = π⁻¹ * (π * (π * d * π⁻¹)) := by rw [hc]
          _ = π * d * π⁻¹ := by group
      have h2 : π⁻¹ * (π * d * π⁻¹) * π = d := by group
      rw [← h2, e']
      exact hd
  have hdvd : orderOf π ∣ 12 := by
    have := orderOf_dvd_natCard (⟨π, hπN⟩ : deckNormalizer)
    rwa [Subgroup.orderOf_mk, card_deckNormalizer] at this
  rw [hπord] at hdvd
  exact hp12 hdvd

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 48, 120, 192}`.** -/
theorem card_coverAut_mem' :
    Nat.card (Analytic.Aut H) ∈ ({12, 48, 120, 192} : Finset ℕ) := by
  have h := card_coverAut_mem
  have h7 : Nat.card (Analytic.Aut H) ≠ 84 := fun e =>
    not_card_eq_twelve_mul_prime (p := 7) (by norm_num) (by norm_num)
      (by intro k hk hk1; have := Nat.le_of_dvd (by norm_num) hk; interval_cases k <;> simp_all)
      (by rw [e])
  have h13 : Nat.card (Analytic.Aut H) ≠ 156 := fun e =>
    not_card_eq_twelve_mul_prime (p := 13) (by norm_num) (by norm_num)
      (by intro k hk hk1; have := Nat.le_of_dvd (by norm_num) hk; interval_cases k <;> simp_all)
      (by rw [e])
  have h19 : Nat.card (Analytic.Aut H) ≠ 228 := fun e =>
    not_card_eq_twelve_mul_prime (p := 19) (by norm_num) (by norm_num)
      (by intro k hk hk1; have := Nat.le_of_dvd (by norm_num) hk; interval_cases k <;> simp_all)
      (by rw [e])
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

end Level37
end Paper60

#print axioms Paper60.Level37.normalizerAut_mul
#print axioms Paper60.Level37.frickeLift_conj
#print axioms Paper60.Level37.not_card_eq_twelve_mul_prime
#print axioms Paper60.Level37.card_coverAut_mem'
