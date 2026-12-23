import Paper60.SectionEight.ThirtyTransfer
import Paper60.SectionEight.Central80Orbit

/-! # The odd Sylow subgroups at orders 160 and 288

The last branch orbit has 32 points. Each odd Sylow subgroup accounts
for at most six of them at order 160, or four at order 288. The Sylow
congruences then force exactly sixteen conjugates in both cases.
-/

namespace Paper60.SectionEight.ThirtyBranch

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)

private theorem normal_of_branch (hg : genus ℂ FX = 9)
    (M : Subgroup B) (hM : Nat.card M = 32)
    (z : B) (hz : orderOf z = 2) (hcen : ∀ a, Commute z a)
    {p m k : ℕ} [Fact p.Prime] (hc : Nat.card B = 32 * m)
    (hm : Nat.Coprime 32 m) (hm' : Nat.Coprime 2 m) (hpos : 3 < m)
    (hp : p ^ (32 * m).factorization p = m) (hk : 16 + 2 * m < (k + 1) * (m - 1))
    (hcheck : ∀ n < 33, n ∣ 32 → Nat.ModEq p n 1 → 32 ≤ n * k → n = 16)
    (D : List ℕ) (hD : ∀ x, 2 ≤ x → x ∣ 32 * m → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      32 * m / a + 32 * m / b + 32 * m / c + 16 = 32 * m → a = m ∨ b = m ∨ c = m) :
    M.Normal := by
  let ψ := autField (X := X)
  have hcard : Nat.card A = 32 * m := (Nat.card_congr ψ.toEquiv).symm.trans hc
  obtain ⟨γ, s, hs, -, hr⟩ := exists_branch_finset (X := X) (⊤ : Subgroup A)
  rw [Subgroup.card_top, hcard] at hs hr
  have hgen : 2 * (genus ℂ FX : ℚ) - 2 = 16 := by rw [hg]; norm_num
  rw [hgen] at hr
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ 32 * m := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  obtain ⟨-, a, b, c, heq, hsum⟩ := three_of_branch (K := 16) he (dvd_mul_of_dvd_left (by decide) m)
    (by decide) (by omega) hr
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
  have hpow : p ^ (Nat.card A).factorization p = m := hcard.symm ▸ hp
  have hbound := Central80.orbit_bound_of_genus (b := 16) (p := p) (m := m) (r := 32)
    (k := k) (by rw [hg]; norm_num) hcard (by omega) hpow hk P heP
  obtain ⟨u, hu⟩ := CentralRamification.exists_order_ramificationIdx (⊤ : Subgroup A) P
  have hu' := (ψ.orderOf_eq u).trans (hu.trans heP)
  let S := Sylow.ofCard (p := p) (Subgroup.zpowers (ψ u))
    (by rw [Nat.card_zpowers, hu', hpow])
  have hi : S.index = 32 := by
    have hh := S.toSubgroup.index_mul_card
    have hS : Nat.card S = m := (Nat.card_zpowers _).trans hu'
    rw [hS, hcard] at hh
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hh
  have hd := S.card_dvd_index.trans hi.dvd
  have hs := hcheck _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 32) hd))
    hd (card_sylow_modEq_one p A) hbound
  have hn := ThirtyTransfer.normal_of_sixteen (p := p) (M.map ψ.toMonoidHom)
    ((Subgroup.card_map_of_injective ψ.injective).trans hM) hcard hm hm' (by omega)
    hpow (ψ u) hu' (ψ z) ((ψ.orderOf_eq z).trans hz) (by
      intro a
      obtain ⟨v,rfl⟩ := ψ.surjective a
      exact (hcen v).map ψ) hs
  apply Subgroup.normalizer_eq_top_iff.mp
  apply Subgroup.map_injective (f := ψ.toMonoidHom) ψ.injective
  rw [Subgroup.map_equiv_normalizer_eq, Subgroup.normalizer_eq_top_iff.mpr hn,
    Subgroup.map_top_of_surjective _ ψ.surjective]

set_option maxHeartbeats 1600000 in
theorem normal (hg : genus ℂ FX = 9) (M : Subgroup B) (hM : Nat.card M = 32)
    (z : B) (hz : orderOf z = 2) (hcen : ∀ a, Commute z a)
    (hc : Nat.card B = 160 ∨ Nat.card B = 288) : M.Normal := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases hc with h | h
  · exact normal_of_branch (p := 5) (m := 5) (k := 6) hg M hM z hz hcen h
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
      [2,4,5,8,10,16,20,32,40,80,160]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
  · exact normal_of_branch (p := 3) (m := 9) (k := 4) hg M hM z hz hcen h
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
      [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)

end Paper60.SectionEight.ThirtyBranch
