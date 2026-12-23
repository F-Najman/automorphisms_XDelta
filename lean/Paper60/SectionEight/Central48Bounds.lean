import Paper60.SectionEight.Central80Orbit
import Paper60.SectionEight.Central80Sylow

/-! # Excluding the orders 80, 144 and 336 in genus five

In signatures (2,5,5), (2,3,9) and (2,3,7) the last branch orbit has 16, 16
and 48 points, with Sylow stabilizer of order 5, 9 and 7 respectively. There are
too few Sylow subgroups to cover the orbit unless both counts are 16. In that case the cyclic stabilizer
is self-normalizing, giving a normal subgroup of order 16 by transfer. If this forces
a central involution, it would normalize the odd Sylow subgroup. This
is impossible because the latter is self-normalizing.
-/

namespace Paper60.SectionEight.Central80

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork
open scoped Manifold ContDiff

section Branch

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)

/-- A finite signature check forcing a branch orbit contradicts
the Sylow and fixed-point bounds under the indicated numerical conditions. -/
theorem exclude_of_center (hg : genus ℂ FX = 5) {p m k r : ℕ} [Fact p.Prime]
    (M : Subgroup (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)) (hM : Nat.card M = 16)
    (hn : M.Normal → ∃ z ∈ Subgroup.center (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X), orderOf z = 2)
    (hm : 3 < m) (hr16 : 16 ≤ r) (hr2 : 2 ∣ r) (hc : Nat.Coprime 16 m) (hpow : p ^ (r * m).factorization p = m)
    (hk : 8 + 2 * m < (k + 1) * (m - 1))
    (hcheck : ∀ i : Fin (r + 1), i.val ∣ r → Nat.ModEq p i.val 1 →
      (r = 16 → i.val ≠ 16) → i.val * k < r)
    (D : List ℕ) (hD : ∀ x, 2 ≤ x → x ∣ r * m → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      r * m / a + r * m / b + r * m / c + 8 = r * m → a = m ∨ b = m ∨ c = m) :
    Nat.card (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) ≠ r * m := by
  intro hcA
  let ψ := autField (X := X)
  have hcard : Nat.card A = r * m := (Nat.card_congr ψ.toEquiv).symm.trans hcA
  obtain ⟨γ, s, hs, -, hr⟩ := exists_branch_finset (X := X) (⊤ : Subgroup A)
  rw [Subgroup.card_top, hcard] at hs hr
  have hgen : 2 * (genus ℂ FX : ℚ) - 2 = 8 := by rw [hg]; norm_num
  rw [hgen] at hr
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ r * m := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  have hbig : 6 * 8 < r * m := lt_of_lt_of_le (by decide : 6 * 8 < 16 * 4)
    (Nat.mul_le_mul hr16 hm)
  obtain ⟨-, a, b, c, heq, hsum⟩ := three_of_branch (K := 8) he (dvd_mul_of_dvd_left hr2 m)
    (by decide) hbig hr
  have ha := he a (by rw [heq]; simp)
  have hb := he b (by rw [heq]; simp)
  have hcc := he c (by rw [heq]; simp)
  have hmem : m ∈ e := by
    rw [heq]
    rcases htri a (hD _ ha.1 ha.2) b (hD _ hb.1 hb.2) c (hD _ hcc.1 hcc.2) hsum with
      rfl | rfl | rfl <;> simp
  obtain ⟨Q, -, hQ⟩ := Multiset.mem_map.mp hmem
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
    (fixedField_isFunctionField (⊤ : Subgroup A)) (MeromorphicFunction.isFunctionField (X := X)) Q
  have heP : Place.ramificationIdx E P = m :=
    (Place.ramificationIdxIn_eq_ramificationIdx hP).symm.trans hQ
  rw [← hcard] at hpow
  obtain ⟨u, hu⟩ := CentralRamification.exists_order_ramificationIdx (⊤ : Subgroup A) P
  have hcM : Nat.card (M.map ψ.toMonoidHom) = 16 :=
    (Subgroup.card_map_of_injective ψ.injective).trans hM
  have hnM : (M.map ψ.toMonoidHom).Normal → ∃ z ∈ Subgroup.center A, orderOf z = 2 := by
    intro h
    have h' : M.Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      apply Subgroup.map_injective (f := ψ.toMonoidHom) ψ.injective
      rw [Subgroup.map_equiv_normalizer_eq, Subgroup.normalizer_eq_top_iff.mpr h,
        Subgroup.map_top_of_surjective _ ψ.surjective]
    obtain ⟨z,hz,h2⟩ := hn h'
    refine ⟨ψ z, Subgroup.mem_center_iff.mpr ?_, (ψ.orderOf_eq _).trans h2⟩
    intro y
    obtain ⟨x,rfl⟩ := ψ.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
  have hu' := (ψ.orderOf_eq u).trans (hu.trans heP)
  let S := Sylow.ofCard (p := p) (Subgroup.zpowers (ψ u))
    (by rw [Nat.card_zpowers, hu', hpow])
  have hi : S.index = r := by
    have hh := S.toSubgroup.index_mul_card
    have hS : Nat.card S = m := (Nat.card_zpowers _).trans hu'
    rw [hS, hcard] at hh
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hh
  have hd := S.card_dvd_index.trans hi.dvd
  have hne : r = 16 → Nat.card (Sylow p A) ≠ 16 := by
    intro hr'
    rw [hr'] at hcard
    exact (sylow_count_of_center _ hcM hnM hcard (by omega) hc hpow (ψ u) hu').2
  have hlt := hcheck ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega : 0 < r) hd)⟩ hd
    (card_sylow_modEq_one p A) hne
  exact (not_lt_of_ge (orbit_bound hg hcard (by omega) hpow hk P heP)) hlt


/-- The original self-normalizing case. -/
theorem exclude (hg : genus ℂ FX = 5) {p m k r : ℕ} [Fact p.Prime]
    (M : Subgroup (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)) (hM : Nat.card M = 16)
    (hn : Subgroup.normalizer (M : Set (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)) = M)
    (hm : 3 < m) (hr16 : 16 ≤ r) (hr2 : 2 ∣ r) (hc : Nat.Coprime 16 m) (hpow : p ^ (r * m).factorization p = m)
    (hk : 8 + 2 * m < (k + 1) * (m - 1))
    (hcheck : ∀ i : Fin (r + 1), i.val ∣ r → Nat.ModEq p i.val 1 →
      (r = 16 → i.val ≠ 16) → i.val * k < r)
    (D : List ℕ) (hD : ∀ x, 2 ≤ x → x ∣ r * m → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      r * m / a + r * m / b + r * m / c + 8 = r * m → a = m ∨ b = m ∨ c = m) :
    Nat.card (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) ≠ r * m := by
  intro he
  refine exclude_of_center hg M hM ?_ hm hr16 hr2 hc hpow hk hcheck D hD htri he
  intro h
  rw [Subgroup.normalizer_eq_top] at hn
  rw [← hn, Subgroup.card_top, he] at hM
  have := Nat.mul_le_mul hr16 hm
  omega

local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

variable (hg5 : TauCeti.genus ℂ (MeromorphicFunction X) = 5) (M : Subgroup (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)) (hM : Nat.card M = 16)
  (hn : Subgroup.normalizer (M : Set (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)) = M)

local instance : Finite B := Finite.of_injective _ (autField (X := X)).injective
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

include hM hn in
/-- The order of the full group has exact 2-part 16. -/
theorem odd_index : Odd M.index := by
  have h : ¬ 32 ∣ Nat.card B := by
    intro h32
    have := Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 4) h32 hM
    rw [hn, hM] at this
    exact absurd this (by decide)
  have he : M.index * Nat.card M = Nat.card B := M.index_mul_card
  rw [hM] at he
  rw [Nat.odd_iff]
  omega

include hg5 hM in
/-- The order bound when normality of the subgroup of order 16 would
force the existence of a central involution. This includes the case
where the subgroup has a characteristic subgroup of order two. -/
theorem orders_of_center
    (hcenter : M.Normal → ∃ z ∈ Subgroup.center B, orderOf z = 2) :
    Nat.card B ∈ ({16, 32, 48, 64, 96, 160, 192} : Finset ℕ) := by
  have he : Nat.card B = Nat.card A :=
    Nat.card_congr (PlaceStab.autField (X := X)).toEquiv
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := FX)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [hg5]; decide)
  rw [← he, hg5] at hgap
  have hg : 2 * (TauCeti.genus ℂ FX : ℚ) - 2 = 8 := by rw [hg5]; norm_num
  have h112 : Nat.card A ≠ 112 := card_ne_of_nil (X := X) (K := 8)
    [2,4,7,8,14,16,28,56,112] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hg
  have h176 : Nat.card A ≠ 176 := card_ne_of_nil (X := X) (K := 8)
    [2,4,8,11,16,22,44,88,176] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hg
  have h128 : Nat.card A ≠ 128 := card_ne_of_nil (X := X) (K := 8)
    [2,4,8,16,32,64,128] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hg
  rw [← he] at h112 h128 h176
  have h80 : Nat.card B ≠ 80 :=
    exclude_of_center (X := X) (r := 16) (p := 5) (m := 5) (k := 4) hg5 M
      hM hcenter (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) [2,4,5,8,10,16,20,40,80]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
  have h144 : Nat.card B ≠ 144 :=
    exclude_of_center (X := X) (r := 16) (p := 3) (m := 9) (k := 3) hg5 M
      hM hcenter (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) [2,3,4,6,8,9,12,16,18,24,36,48,72,144]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
  have h336 : Nat.card B ≠ 336 :=
    exclude_of_center (X := X) (r := 48) (p := 7) (m := 7) (k := 3) hg5 M
      hM hcenter (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
      [2,3,4,6,7,8,12,14,16,21,24,28,42,48,56,84,112,168,336]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
  have hd : 16 ∣ Nat.card B := hM ▸ M.card_subgroup_dvd_card
  have hp := Nat.card_pos (α := B)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

include hg5 hM hn

/-- A genus-five surface with a self-normalizing subgroup of order 16
has either 16 or 48 automorphisms. -/
theorem two_orders : Nat.card B ∈ ({16, 48} : Finset ℕ) := by
  by_cases h : M.Normal
  · rw [Subgroup.normalizer_eq_top] at hn
    rw [← hn, Subgroup.card_top] at hM
    simp [hM]
  have hp := orders_of_center hg5 M hM (fun he => (h he).elim)
  have hi : M.index * Nat.card M = Nat.card B := M.index_mul_card
  rw [hM] at hi
  have ho := Nat.odd_iff.mp (odd_index M hM hn)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  omega

/-- Earlier, weaker order bound for the self-normalizing case. -/
theorem possible_orders :
    Nat.card B ∈ ({16, 48, 80, 144, 336} : Finset ℕ) := by
  have h := two_orders hg5 M hM hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

theorem exclude_80 : Nat.card B ≠ 80 := by
  have h := two_orders hg5 M hM hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exclude_144 : Nat.card B ≠ 144 := by
  have h := two_orders hg5 M hM hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exclude_336 : Nat.card B ≠ 336 := by
  have h := two_orders hg5 M hM hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

end Branch
end Paper60.SectionEight.Central80
