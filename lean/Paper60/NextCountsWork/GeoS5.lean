import Paper60.NextCountsWork.Geo120

/-! # `X_Δ₃₇(37)`: if `#Aut = 120` then `Aut ≅ S₅`

* `lef_semi`: Riemann–Hurwitz for `⟨u⟩ ⋊ ⟨z⟩`.
* `no_normalize_five` (`hZ` of `Bring.bring_equiv`): an involution commuting with an element of
  order three normalizes no subgroup of order five (`C₁₀`-Lefschetz plus parity on the four
  fixed places of the order-five element, resp. `D₅`-Lefschetz).
* `card_centralizer_three`, `hC_AF` (`hC`): centralizers of elements of order three have order
  six (from `#N(D) = 12` and the Fricke lift inverting the deck group `D`).
* `autEquivS5`: `#Aut = 120 → Nonempty (Aut(F/ℂ) ≃* Perm (Fin 5))`.
-/

namespace Paper60
namespace Level37
namespace Geo

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Subgroup

local notation "AF" => CoverField ≃ₐ[ℂ] CoverField
local notation "PL" => Place ℂ CoverField

section Finite

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open Classical

variable [Finite AF]

/-- **Riemann–Hurwitz for `⟨u⟩ ⋊ ⟨z⟩`** (`z² = 1`, `z u z⁻¹ = u^r`, `z ∉ ⟨u⟩`). -/
theorem lef_semi (u z : AF) (n r : ℕ) (hu : orderOf u = n) (hz : z ^ 2 = 1)
    (hconj : z * u * z⁻¹ = u ^ r) (hnot : z ∉ zpowers u) :
    ∃ γ : ℕ, (6 : ℤ) = (n * 2 : ℕ) * (2 * (γ : ℤ) - 2) +
      ∑ i ∈ Finset.range n, ((if u ^ i = 1 then 0 else (fx (u ^ i) : ℤ)) +
        if u ^ i * z = 1 then 0 else (fx (u ^ i * z) : ℤ)) := by
  have hn : 0 < n := hu ▸ (isOfFinOrder_of_finite u).orderOf_pos
  have hun : u ^ n = 1 := hu ▸ pow_orderOf_eq_one u
  have hcomm : ∀ b c : ℕ, z ^ b * u ^ c = u ^ (r ^ b * c) * z ^ b := by
    intro b c
    have h1 := Bring.conj_pow_iter hconj b
    have h2 : z ^ b * u ^ c * (z ^ b)⁻¹ = u ^ (r ^ b * c) := by
      rw [← conj_pow, h1, ← pow_mul]
    calc z ^ b * u ^ c = z ^ b * u ^ c * (z ^ b)⁻¹ * z ^ b := by group
      _ = _ := by rw [h2]
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hz)
  have hui : u⁻¹ = u ^ (n - 1) := inv_eq_of_mul_eq_one_right (by
    rw [← pow_succ', Nat.sub_add_cancel hn, hun])
  let G : Subgroup AF :=
    { carrier := {g | ∃ a b : ℕ, g = u ^ a * z ^ b}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
        refine ⟨a + r ^ b * c, b + e, ?_⟩
        calc u ^ a * z ^ b * (u ^ c * z ^ e) = u ^ a * (z ^ b * u ^ c) * z ^ e := by
              simp only [mul_assoc]
          _ = u ^ a * (u ^ (r ^ b * c) * z ^ b) * z ^ e := by rw [hcomm]
          _ = _ := by rw [pow_add, pow_add]; simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        refine ⟨r ^ b * ((n - 1) * a), b, ?_⟩
        rw [mul_inv_rev, ← inv_pow, hzi, ← inv_pow, hui, ← pow_mul]
        exact hcomm b _ }
  let φ : Fin n × Fin 2 → AF := fun p ↦ u ^ (p.1 : ℕ) * z ^ (p.2 : ℕ)
  have hinj : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [φ] at h
    have hj := j.isLt
    have hj' := j'.isLt
    have hii : ∀ a b : Fin n, u ^ (a : ℕ) = u ^ (b : ℕ) → a = b := fun a b hab ↦
      Fin.ext (pow_injOn_Iio_orderOf (by rw [hu]; exact a.isLt) (by rw [hu]; exact b.isLt) hab)
    have hmemz : ∀ a b : ℕ, u ^ a = u ^ b * z → False := fun a b hab ↦ hnot (by
      have : z = (u ^ b)⁻¹ * u ^ a := by rw [hab]; group
      rw [this]
      exact mul_mem (inv_mem (pow_mem (mem_zpowers u) b)) (pow_mem (mem_zpowers u) a))
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with e | e <;>
      rcases (show (j' : ℕ) = 0 ∨ (j' : ℕ) = 1 by omega) with e' | e' <;>
      rw [e, e'] at h <;> simp only [pow_zero, pow_one, mul_one] at h
    · exact Prod.ext (hii i i' h) (Fin.ext (e.trans e'.symm))
    · exact (hmemz _ _ h).elim
    · exact (hmemz _ _ h.symm).elim
    · exact Prod.ext (hii i i' (mul_right_cancel h)) (Fin.ext (e.trans e'.symm))
  have hmem : ∀ p, φ p ∈ G := fun p ↦ ⟨p.1, p.2, rfl⟩
  have hsurj : ∀ g ∈ G, ∃ p, φ p = g := by
    rintro g ⟨a, b, rfl⟩
    refine ⟨(⟨a % n, Nat.mod_lt _ hn⟩, ⟨b % 2, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    simp only [φ]
    rw [← pow_eq_mod hun, ← pow_eq_mod hz]
  obtain ⟨γ, h⟩ := lef_index G φ hinj hmem hsurj
  refine ⟨γ, ?_⟩
  rw [h, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.sum_prod_type]
  simp only [φ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (if u ^ i = 1 then (0 : ℤ) else (fx (u ^ i) : ℤ)) +
    if u ^ i * z = 1 then 0 else (fx (u ^ i * z) : ℤ)) n]

/-- **`hZ`**: an involution commuting with an element of order three normalizes no subgroup of
order five. -/
theorem no_normalize_five {z d f : AF} (hz : orderOf z = 2) (hd : orderOf d = 3)
    (hf : orderOf f = 5) (hc : z * d = d * z) : z * f * z⁻¹ ∉ zpowers f := by
  intro hmem
  have hz2 : z ^ 2 = 1 := by have := pow_orderOf_eq_one z; rwa [hz] at this
  have hf5 : f ^ 5 = 1 := by have := pow_orderOf_eq_one f; rwa [hf] at this
  have hfz : fx z = 6 := fx_inv_comm hz hd hc
  obtain ⟨k, hk, hkx⟩ := Bring.exists_pow_lt (by rw [hf]; norm_num) hmem
  rw [hf] at hk
  have hsq : f = f ^ (k ^ 2) := by
    have := Bring.conj_pow_iter hkx.symm 2
    rwa [hz2, one_mul, inv_one, mul_one] at this
  have no4 : f ≠ f ^ 4 := by
    intro h
    have e : f ^ 3 * f = 1 * f := by rw [one_mul, ← pow_succ]; exact h.symm
    have := orderOf_dvd_of_pow_eq_one (mul_right_cancel e)
    rw [hf] at this
    norm_num at this
  have hnot : z ∉ zpowers f := fun hzm ↦ by
    have := orderOf_dvd_of_mem_zpowers hzm
    rw [hz, hf] at this
    norm_num at this
  interval_cases k
  · norm_num at hsq
    rw [hsq, orderOf_one] at hf
    norm_num at hf
  · -- the commuting case: `C₁₀`-Lefschetz and parity on the four fixed places of `f`
    have hzf : z * f = f * z := by
      calc z * f = z * f * z⁻¹ * z := by group
        _ = f * z := by rw [← hkx, pow_one]
    have hcomm : Commute z f := hzf
    set σ := z * f with hσdef
    have hσ : orderOf σ = 10 := by
      rw [hσdef, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz, hf]; norm_num), hz, hf]
    have h5 : σ ^ 5 = z := by
      rw [hσdef, hcomm.mul_pow, hf5, mul_one, pow_eq_mod hz2]
      norm_num
    have h6 : σ ^ 6 = f := by
      rw [hσdef, hcomm.mul_pow, pow_eq_mod hz2 6, pow_eq_mod hf5 6]
      norm_num
    have fe : ∀ k, k ≠ 0 → k % 2 = 0 → k < 10 → fx (σ ^ k) = 4 := by
      intro k hk0 hk2 hk10
      apply fx_five
      rw [orderOf_pow_eq hσ k hk0]
      interval_cases k <;> first | omega | rfl
    obtain ⟨γ, h⟩ := lef_cyclic σ 10 hσ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, ↓reduceIte, if_true,
      eq_self_iff_true, zero_add] at h
    simp only [pow_ne_one' hσ 1 (by norm_num) (by norm_num),
      pow_ne_one' hσ 2 (by norm_num) (by norm_num), pow_ne_one' hσ 3 (by norm_num) (by norm_num),
      pow_ne_one' hσ 4 (by norm_num) (by norm_num), pow_ne_one' hσ 5 (by norm_num) (by norm_num),
      pow_ne_one' hσ 6 (by norm_num) (by norm_num), pow_ne_one' hσ 7 (by norm_num) (by norm_num),
      pow_ne_one' hσ 8 (by norm_num) (by norm_num), pow_ne_one' hσ 9 (by norm_num) (by norm_num),
      ↓reduceIte, if_false] at h
    rw [pow_one, fe 2 (by norm_num) (by norm_num) (by norm_num),
      fe 4 (by norm_num) (by norm_num) (by norm_num), fe 6 (by norm_num) (by norm_num) (by norm_num),
      fe 8 (by norm_num) (by norm_num) (by norm_num),
      fx_pow_coprime (k := 3) (k' := 7) hσ (by norm_num),
      fx_pow_coprime (k := 7) (k' := 3) hσ (by norm_num),
      fx_pow_coprime (k := 9) (k' := 9) hσ (by norm_num), h5, hfz] at h
    have ha : fx σ = 1 := by omega
    -- parity
    set S := {P : PL | P.map f = P} with hSdef
    have hf1 : f ≠ 1 := fun e ↦ by rw [e, orderOf_one] at hf; norm_num at hf
    have hS : S.Finite := fix_finite' hf1
    have : Fintype S := hS.fintype
    let g : S → S := fun P ↦ ⟨P.1.map z, by
      show (P.1.map z).map f = P.1.map z
      rw [← pm_mul, ← hzf, pm_mul, show P.1.map f = P.1 from P.2]⟩
    have hg : g^[2 ^ 1] = id := by
      funext P
      apply Subtype.ext
      show (P.1.map z).map z = P.1
      rw [← pm_mul, ← sq, hz2, pm_one]
    have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := g) hg
    have h1 : Fintype.card S = 4 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact fx_five hf
    have h2 : Fintype.card (Function.fixedPoints g) = fx σ := by
      rw [← Nat.card_eq_fintype_card]
      unfold fx
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_congr
        { toFun := fun y ↦ ⟨y.1.1, by
            show y.1.1.map (z * f) = y.1.1
            rw [pm_mul, show y.1.1.map f = y.1.1 from y.1.2]
            exact congrArg Subtype.val y.2⟩
          invFun := fun y ↦ ⟨⟨y.1, by
            have := fix_sub_pow σ 6 y.2
            rwa [h6] at this⟩, Subtype.ext (by
              have := fix_sub_pow σ 5 y.2
              rw [h5] at this
              exact this)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, h2, ha] at hmod
    exact absurd hmod (by decide)
  · exact no4 (hsq.trans (by norm_num))
  · exact no4 (hsq.trans (by rw [pow_eq_mod hf5]; norm_num))
  · -- the inverting case: `D₅`-Lefschetz
    have hconj : z * f * z⁻¹ = f ^ 4 := hkx.symm
    obtain ⟨γ, h⟩ := lef_semi f z 5 4 hf hz2 hconj hnot
    have hf4 : (f ^ 4)⁻¹ = f := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hf5])
    have hzf' : z * f⁻¹ = f * z := by
      have e : z * f⁻¹ * z⁻¹ = f := by
        rw [show z * f⁻¹ * z⁻¹ = (z * f * z⁻¹)⁻¹ by group, hconj, hf4]
      calc z * f⁻¹ = z * f⁻¹ * z⁻¹ * z := by group
        _ = f * z := by rw [e]
    have shift : ∀ i : ℕ, fx (f ^ (i + 2) * z) = fx (f ^ i * z) := by
      intro i
      have e : f * (f ^ i * z) * f⁻¹ = f ^ (i + 2) * z := by
        calc f * (f ^ i * z) * f⁻¹ = f * f ^ i * (z * f⁻¹) := by simp only [mul_assoc]
          _ = f * f ^ i * (f * z) := by rw [hzf']
          _ = f ^ (i + 2) * z := by rw [← pow_succ', ← mul_assoc, ← pow_succ]
      rw [← e, fx_conj]
    have hne : ∀ i : ℕ, f ^ i * z ≠ 1 := fun i e ↦ hnot (by
      have : z = (f ^ i)⁻¹ := eq_inv_of_mul_eq_one_right e
      rw [this]
      exact inv_mem (pow_mem (mem_zpowers f) i))
    have g0 : fx (f ^ 0 * z) = 6 := by rw [pow_zero, one_mul, hfz]
    have g2 : fx (f ^ 2 * z) = 6 := by rw [shift 0, g0]
    have g4 : fx (f ^ 4 * z) = 6 := by rw [shift 2, g2]
    have g1 : fx (f ^ 1 * z) = 6 := by
      rw [← g4, ← shift 4, pow_eq_mod hf5 (4 + 2)]
    have g3 : fx (f ^ 3 * z) = 6 := by rw [shift 1, g1]
    have fe : ∀ i, 0 < i → i < 5 → fx (f ^ i) = 4 := by
      intro i hi0 hi5
      apply fx_five
      rw [orderOf_pow_eq hf i (by omega)]
      interval_cases i <;> rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hne, ↓reduceIte,
      if_true, if_false, eq_self_iff_true, zero_add, pow_zero,
      pow_ne_one' hf 1 (by norm_num) (by norm_num),
      pow_ne_one' hf 2 (by norm_num) (by norm_num), pow_ne_one' hf 3 (by norm_num) (by norm_num),
      pow_ne_one' hf 4 (by norm_num) (by norm_num)] at h
    rw [g1, g2, g3, g4, fe 1 (by norm_num) (by norm_num), fe 2 (by norm_num) (by norm_num),
      fe 3 (by norm_num) (by norm_num), fe 4 (by norm_num) (by norm_num)] at h
    rw [one_mul, hfz] at h
    omega

end Finite

/-! ### `hC` -/

theorem card_centralizer_deck {s : Analytic.Aut H} (hs : s ∈ deckGroup) (hs1 : s ≠ 1) :
    Nat.card (centralizer ({s} : Set (Analytic.Aut H))) = 6 := by
  classical
  have hs3 : orderOf s = 3 := orderOf_deck hs hs1
  set C := centralizer ({s} : Set (Analytic.Aut H)) with hCdef
  set F := frickeLift with hFdef
  have hD : deckGroup = zpowers s := by
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · exact (zpowers_le).mpr hs
    · rw [card_deckGroup, Nat.card_zpowers, hs3]
  have hmemC : ∀ g, g ∈ C ↔ g * s = s * g := fun g ↦ mem_centralizer_singleton_iff
  have hCN : C ≤ deckNormalizer := by
    intro g hg
    have hgs : Commute g s := (hmemC g).mp hg
    have hcomm : ∀ h ∈ deckGroup, g * h * g⁻¹ = h := by
      intro h hh
      rw [hD] at hh
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hh
      rw [(hgs.zpow_right k).eq, mul_inv_cancel_right]
    rw [mem_normalizer_iff]
    intro h
    constructor
    · intro hh; rw [hcomm h hh]; exact hh
    · intro hh
      have e := hcomm _ hh
      have e' : g * h * g⁻¹ = h := mul_left_cancel (mul_right_cancel e)
      rw [e'] at hh; exact hh
  have hFconj : ∀ h ∈ deckGroup, F * h * F⁻¹ = h⁻¹ := fun h hh ↦ frickeLift_conj hh
  have hF : F ∈ deckNormalizer := by
    rw [mem_normalizer_iff]
    intro h
    constructor
    · intro hh; rw [hFconj h hh]; exact inv_mem hh
    · intro hh
      have e : h = (F * h * F⁻¹)⁻¹ := by
        have := hFconj _ (inv_mem hh)
        rw [inv_inv, show F * (F * h * F⁻¹)⁻¹ * F⁻¹ = F * (F * h⁻¹ * F⁻¹) * F⁻¹ by group] at this
        have := mul_left_cancel (mul_right_cancel this)
        rw [show (F * h * F⁻¹)⁻¹ = F * h⁻¹ * F⁻¹ by group]
        exact this.symm
      rw [e]; exact inv_mem hh
  have hFC : F ∉ C := by
    intro hFm
    have h1 : F * s * F⁻¹ = s := by rw [(hmemC F).mp hFm, mul_inv_cancel_right]
    rw [hFconj s hs] at h1
    have h2 : s ^ 2 = 1 := by
      rw [sq]; nth_rewrite 1 [← h1]; exact inv_mul_cancel s
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hs3] at this
    norm_num at this
  have hs3' : s ^ 3 = 1 := by have := pow_orderOf_eq_one s; rwa [hs3] at this
  have hs2 : s⁻¹ = s ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hs3'])
  have key : ∀ n ∈ deckNormalizer, n ∈ C ∨ F⁻¹ * n ∈ C := by
    intro n hn
    have hns : n * s * n⁻¹ ∈ zpowers s := by rw [← hD]; exact (mem_normalizer_iff.mp hn s).mp hs
    obtain ⟨k, hk, hkx⟩ := Bring.exists_pow_lt (by rw [hs3]; norm_num) hns
    rw [hs3] at hk
    interval_cases k
    · exfalso
      apply hs1
      rw [pow_zero] at hkx
      calc s = n⁻¹ * (n * s * n⁻¹) * n := by group
        _ = 1 := by rw [← hkx]; group
    · left
      rw [hmemC]
      calc n * s = n * s * n⁻¹ * n := by group
        _ = s * n := by rw [← hkx, pow_one]
    · right
      rw [hmemC]
      calc F⁻¹ * n * s = F⁻¹ * (n * s * n⁻¹) * n := by group
        _ = F⁻¹ * (F * s * F⁻¹) * n := by rw [← hkx, hFconj s hs, hs2]
        _ = s * (F⁻¹ * n) := by group
  have hNfin : Finite deckNormalizer :=
    Nat.finite_of_card_ne_zero (by rw [card_deckNormalizer]; norm_num)
  have hCfin : Finite C := Finite.of_injective _ (Subgroup.inclusion_injective hCN)
  let ι : deckNormalizer → C ⊕ C := fun n ↦
    if h : (n : Analytic.Aut H) ∈ C then Sum.inl ⟨n, h⟩
    else Sum.inr ⟨F⁻¹ * n, (key n n.2).resolve_left h⟩
  have hι : Function.Injective ι := by
    intro a b hab
    simp only [ι] at hab
    split_ifs at hab <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, mul_right_inj,
        reduceCtorEq] at hab <;>
      exact Subtype.ext hab
  have hle := Nat.card_le_card_of_injective ι hι
  rw [Nat.card_sum, card_deckNormalizer] at hle
  have hdvd : Nat.card C ∣ 12 := card_deckNormalizer ▸ Subgroup.card_dvd_of_le hCN
  have h3 : 3 ∣ Nat.card C := hs3 ▸ Bring.orderOf_dvd_card_of_mem ((hmemC s).mpr rfl)
  have hne : Nat.card C ≠ 12 := by
    intro h12
    apply hFC
    have : C = deckNormalizer :=
      Subgroup.eq_of_le_of_card_ge hCN (by rw [h12, card_deckNormalizer])
    rw [this]; exact hF
  have hle12 := Nat.le_of_dvd (by norm_num) hdvd
  generalize Nat.card C = c at *
  interval_cases c <;> omega

theorem card_centralizer_three {v : Analytic.Aut H} (hv : orderOf v = 3) :
    Nat.card (centralizer ({v} : Set (Analytic.Aut H))) = 6 := by
  obtain ⟨c, s, hs, hs1, rfl⟩ := exists_conj_mem_deck hv
  rw [← card_centralizer_deck hs hs1]
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj c).symm.toEquiv fun g ↦ ?_)
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  change g * (c * s * c⁻¹) = c * s * c⁻¹ * g ↔ c⁻¹ * g * c * s = s * (c⁻¹ * g * c)
  constructor
  · intro h
    have := congrArg (fun x ↦ c⁻¹ * x * c) h
    calc c⁻¹ * g * c * s = c⁻¹ * (g * (c * s * c⁻¹)) * c := by group
      _ = c⁻¹ * (c * s * c⁻¹ * g) * c := this
      _ = s * (c⁻¹ * g * c) := by group
  · intro h
    have := congrArg (fun x ↦ c * x * c⁻¹) h
    calc g * (c * s * c⁻¹) = c * (c⁻¹ * g * c * s) * c⁻¹ := by group
      _ = c * (s * (c⁻¹ * g * c)) * c⁻¹ := this
      _ = c * s * c⁻¹ * g := by group

theorem hC_AF (d : AF) (hd : orderOf d = 3) : Nat.card (centralizer ({d} : Set AF)) = 6 := by
  have hv : orderOf (autField.symm d) = 3 :=
    (orderOf_injective autField.symm.toMonoidHom autField.symm.injective d).trans hd
  rw [← card_centralizer_three hv]
  refine Nat.card_congr (Equiv.subtypeEquiv autField.symm.toEquiv fun g ↦ ?_)
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  change g * d = d * g ↔ autField.symm g * autField.symm d = autField.symm d * autField.symm g
  rw [← map_mul, ← map_mul, autField.symm.injective.eq_iff]

/-- **`Aut(X_Δ₃₇(37)) ≅ S₅` in the hypothetical order-120 case.** -/
theorem autEquivS5 (h120 : Nat.card (Analytic.Aut H) = 120) :
    Nonempty (AF ≃* Equiv.Perm (Fin 5)) := by
  haveI : Finite AF := Finite.of_injective _ autField.symm.injective
  have hcard : Nat.card AF = 120 := by rw [← h120]; exact Nat.card_congr autField.symm.toEquiv
  exact Bring.bring_equiv hcard hC_AF (fun _ _ _ hz hd hf hc ↦ no_normalize_five hz hd hf hc)

end Geo
end Level37
end Paper60

#print axioms Paper60.Level37.Geo.lef_semi
#print axioms Paper60.Level37.Geo.no_normalize_five
#print axioms Paper60.Level37.Geo.hC_AF
#print axioms Paper60.Level37.Geo.autEquivS5
