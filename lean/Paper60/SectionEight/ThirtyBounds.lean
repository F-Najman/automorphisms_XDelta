import Paper60.SectionEight.ThirtyCentral
import Paper60.SectionEight.Central80Orbit

/-! # Bounds for the automorphism group of X₁(30)

In genus nine an action attaining the Hurwitz bound would have a branch
orbit of length 96 with stabilizer of order seven. Each such subgroup
can account for at most five points. Sylow theory allows at most eight
such subgroups.
-/

namespace Paper60.SectionEight.ThirtyBounds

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

set_option maxHeartbeats 2800000 in
theorem not_hurwitz (hg : genus ℂ FX = 9) : Nat.card A ≠ 672 := by
  intro hcard
  let D : List ℕ := [2, 3, 4, 6, 7, 8, 12, 14, 16, 21, 24, 28, 32, 42, 48, 56, 84, 96, 112, 168, 224, 336, 672]
  have hD : ∀ x, 2 ≤ x → x ∣ 672 → x ∈ D :=
    mem_of_bounded (by decide) (by decide +kernel)
  have htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, 672 / a + 672 / b + 672 / c + 16 = 672 →
      a = 7 ∨ b = 7 ∨ c = 7 := by decide +kernel
  obtain ⟨γ, s, hs, -, hr⟩ := exists_branch_finset (X := X) (⊤ : Subgroup A)
  rw [Subgroup.card_top, hcard] at hs hr
  have hgen : 2 * (genus ℂ FX : ℚ) - 2 = 16 := by rw [hg]; norm_num
  rw [hgen] at hr
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ 672 := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  obtain ⟨-, a, b, c, heq, hsum⟩ := three_of_branch (K := 16) he (by decide)
    (by decide) (by decide) hr
  have ha := he a (by rw [heq]; simp)
  have hb := he b (by rw [heq]; simp)
  have hcc := he c (by rw [heq]; simp)
  have hmem : 7 ∈ e := by
    rw [heq]
    rcases htri a (hD _ ha.1 ha.2) b (hD _ hb.1 hb.2) c (hD _ hcc.1 hcc.2) hsum with
      rfl | rfl | rfl <;> simp
  obtain ⟨Q, -, hQ⟩ := Multiset.mem_map.mp hmem
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
    (fixedField_isFunctionField (⊤ : Subgroup A)) (MeromorphicFunction.isFunctionField (X := X)) Q
  have heP : Place.ramificationIdx E P = 7 :=
    (Place.ramificationIdxIn_eq_ramificationIdx hP).symm.trans hQ
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpow : 7 ^ (Nat.card A).factorization 7 = 7 := by rw [hcard]; decide +kernel
  have hbound := Central80.orbit_bound_of_genus (b := 16) (p := 7) (m := 7) (r := 96)
    (k := 5) (by rw [hg]; norm_num) hcard (by decide) hpow (by decide) P heP
  let S : Sylow 7 A := Classical.arbitrary _
  have hi : S.index = 96 := by
    have hh := S.toSubgroup.index_mul_card
    rw [S.card_eq_multiplicity, hpow, hcard] at hh
    omega
  have hd := S.card_dvd_index.trans hi.dvd
  have hc : Nat.card (Sylow 7 A) % 7 = 1 := card_sylow_modEq_one 7 A
  have small : ∀ n < 97, n ∣ 96 → n % 7 = 1 → n ≤ 8 := by decide +kernel
  have := small _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 96) hd)) hd hc
  omega

set_option maxHeartbeats 2000000 in
theorem possible_orders (hg : genus ℂ FX = 9) (hd : 32 ∣ Nat.card B) :
    Nat.card B ∈ ({32,64,96,128,160,192,288,320,384} : Finset ℕ) := by
  have he : Nat.card B = Nat.card A := Nat.card_congr (autField (X := X)).toEquiv
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := FX)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [hg]; decide)
  rw [hg] at hgap
  have hgen : 2 * (TauCeti.genus ℂ FX : ℚ) - 2 = 16 := by rw [hg]; norm_num
  have h672 := not_hurwitz hg
  have h224 : Nat.card A ≠ 224 := card_ne_of_nil (X := X) (K := 16)
    [2, 4, 7, 8, 14, 16, 28, 32, 56, 112, 224] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hgen
  have h256 : Nat.card A ≠ 256 := card_ne_of_nil (X := X) (K := 16)
    [2, 4, 8, 16, 32, 64, 128, 256] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hgen
  have h352 : Nat.card A ≠ 352 := card_ne_of_nil (X := X) (K := 16)
    [2, 4, 8, 11, 16, 22, 32, 44, 88, 176, 352] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hgen
  have hp := Nat.card_pos (α := A)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.SectionEight.ThirtyBounds

namespace Paper60.SectionEight.Thirty

attribute [local instance] finite_aut finite_field_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem possible_orders :
    Nat.card G ∈ ({32,64,96,128,160,192,288,320,384} : Finset ℕ) :=
  ThirtyBounds.possible_orders genus_field thirty_two_dvd

/-- All other orders would already enlarge the centralizer of the deck involution. -/
theorem orders_of_card_C (h : Nat.card C = 32) :
    Nat.card G ∈ ({32,160,288} : Finset ℕ) := by
  have h64 : ¬ 64 ∣ Nat.card G := by
    intro hd
    have := (sixty_four_dvd_normalizer hd).trans (Subgroup.card_dvd_of_le N_le_C)
    rw [h] at this
    contradiction
  have h96 : Nat.card G ≠ 96 := by
    intro he
    have hi := M.index_mul_card
    rw [he, card_M] at hi
    rw [central_of_index_le_three (by omega), Subgroup.card_top, he] at h
    contradiction
  have hp := possible_orders
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  omega

end Paper60.SectionEight.Thirty
