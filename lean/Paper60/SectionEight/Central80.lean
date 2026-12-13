import Paper60.SectionEight.Central24
import Paper60.SectionEight.Central80Orbit
import Paper60.SectionEight.Central80Sylow

/-! # Excluding the orders 80, 144 and 336 at X₁(24)

In signatures (2,5,5), (2,3,9) and (2,3,7) the last branch orbit has 16, 16
and 48 points, with Sylow stabilizer of order 5, 9 and 7 respectively. There are
too few Sylow subgroups to cover the orbit unless both counts are 16. In that case the cyclic stabilizer
is self-normalizing, giving a normal subgroup of order 16 by transfer. This
contradicts the self-normalization of the modular subgroup.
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
  have hnM : Subgroup.normalizer (M.map ψ.toMonoidHom : Set A) = M.map ψ.toMonoidHom := by
    rw [← Subgroup.map_equiv_normalizer_eq, hn]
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
    exact (sylow_count _ hcM hnM hcard (by omega) hc hpow (ψ u) hu').2
  have hlt := hcheck ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega : 0 < r) hd)⟩ hd
    (card_sylow_modEq_one p A) hne
  exact (not_lt_of_ge (orbit_bound hg hcard (by omega) hpow hk P heP)) hlt

end Branch

open Paper60.Analytic Paper60.ClaudeWork.CorollaryX1 X1Covers CentralCovers24

noncomputable section

local instance : CompactSpace X :=
  (X1Group 24).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  (X1Group 24).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem genus_field : TauCeti.genus ℂ (MeromorphicFunction X) = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_x1_24)

local instance : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [genus_field]; decide)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem card_aut_ne_80 : Nat.card (X1Aut 24) ≠ 80 :=
  exclude (X := X) (r := 16) (p := 5) (m := 5) (k := 4) genus_field M
    Central24.modular_card Central24.normalizer_modular (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) [2,4,5,8,10,16,20,40,80]
    (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)

theorem card_aut_ne_144 : Nat.card (X1Aut 24) ≠ 144 :=
  exclude (X := X) (r := 16) (p := 3) (m := 9) (k := 3) genus_field M
    Central24.modular_card Central24.normalizer_modular (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) [2,3,4,6,8,9,12,16,18,24,36,48,72,144]
    (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)

theorem card_aut_ne_336 : Nat.card (X1Aut 24) ≠ 336 :=
  exclude (X := X) (r := 48) (p := 7) (m := 7) (k := 3) genus_field M
    Central24.modular_card Central24.normalizer_modular (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)
    [2,3,4,6,7,8,12,14,16,21,24,28,42,48,56,84,112,168,336]
    (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)

/-- At level 24 only 16 and 48 remain as possible full orders. -/
theorem card_aut_mem :
    Nat.card (X1Aut 24) ∈ ({16, 48} : Finset ℕ) := by
  simpa only [Finset.mem_insert, Finset.mem_singleton, card_aut_ne_80, card_aut_ne_144,
    card_aut_ne_336, false_or, or_false] using Central24.card_aut_mem

end

end Paper60.SectionEight.Central80
