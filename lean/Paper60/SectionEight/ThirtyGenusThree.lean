import Paper60.SectionEight.ThirtyParity
import Paper60.SectionEight.Central80Orbit
import Mathlib.GroupTheory.Transfer

/-! # The obstruction to order five on the genus-three base

With eight dividing the automorphism order, the Hurwitz gap leaves only
40 and 80 as multiples of five. A Sylow subgroup accounts for at most
three points of the orbit with stabilizer of order five. At order 80 the
resulting self-normalizing Sylow subgroup gives a quotient of order five,
which the signature (2,4,5) forbids.
-/

namespace Paper60.SectionEight.ThirtyGenusThree

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork Subgroup
open scoped Manifold ContDiff

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem quotient {G : Type*} [Group G] [Finite G] (P : Sylow 5 G)
    (hP : Nat.card P = 5) (hs : Nat.card (Sylow 5 G) = P.index) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = 5 := by
  have he : normalizer (P : Set G) = P := by
    apply Eq.symm
    apply eq_of_index_dvd_index le_normalizer
    change P.index ∣ (normalizer (P : Set G)).index
    rw [← P.card_eq_index_normalizer, hs]
  have hcent : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    rw [he]
    have : IsCyclic P := isCyclic_of_prime_card hP
    have : IsMulCommutative (P : Subgroup G) := this.isMulCommutative
    exact le_centralizer _
  let f := MonoidHom.transferSylow P hcent
  exact ⟨f.ker, inferInstance,
    (MonoidHom.ker_transferSylow_isComplement' P hcent).symm.index_eq_card.trans hP⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)

private theorem exclude (hg : genus ℂ FX = 3) {r : ℕ} (hr : r = 8 ∨ r = 16)
    (D : List ℕ) (hD : ∀ x, 2 ≤ x → x ∣ r * 5 → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      r * 5 / a + r * 5 / b + r * 5 / c + 4 = r * 5 →
      (5 ∈ ({a,b,c} : Multiset ℕ)) ∧
      (r = 16 → (({a,b,c} : Multiset ℕ).filter (fun i => 5 ∣ i)).card ≤ 1)) :
    Nat.card A ≠ r * 5 := by
  intro hc
  obtain ⟨s, hs, hmem, hRH⟩ := exists_branch_finset_genus (X := X) (⊤ : Subgroup A)
  rw [card_top, hc] at hs hRH
  rw [show 2 * (genus ℂ FX : ℚ) - 2 = 4 by rw [hg]; norm_num] at hRH
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ r * 5 := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  obtain ⟨h0,a,b,c,heq,hsum⟩ := three_of_branch (K := 4) he (by omega)
    (by decide) (by omega) hRH
  have hd (x) (hx : x ∈ e) := hD x (he x hx).1 (he x hx).2
  obtain ⟨hf, hone⟩ := htri a (hd _ (by rw [heq]; simp)) b (hd _ (by rw [heq]; simp))
    c (hd _ (by rw [heq]; simp)) hsum
  rw [← heq] at hf
  obtain ⟨Q, -, hQ⟩ := Multiset.mem_map.mp hf
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
    (fixedField_isFunctionField (⊤ : Subgroup A)) (MeromorphicFunction.isFunctionField (X := X)) Q
  have heP : Place.ramificationIdx E P = 5 :=
    (Place.ramificationIdxIn_eq_ramificationIdx hP).symm.trans hQ
  have hpow : 5 ^ (Nat.card A).factorization 5 = 5 := by
    rw [hc]
    rcases hr with rfl | rfl <;> decide +kernel
  have hbound := Central80.orbit_bound_of_genus (b := 4) (p := 5) (m := 5) (r := r)
    (k := 3) (by rw [hg]; norm_num) hc (by decide) hpow (by decide) P heP
  let S : Sylow 5 A := Classical.arbitrary _
  have hS : Nat.card S = 5 := S.card_eq_multiplicity.trans hpow
  have hi : S.index = r := by
    have hh := S.toSubgroup.index_mul_card
    rw [hS, hc] at hh
    omega
  have hdiv := S.card_dvd_index.trans hi.dvd
  have hu := Nat.le_of_dvd (by omega : 0 < r) hdiv
  have hmod : Nat.card (Sylow 5 A) % 5 = 1 := card_sylow_modEq_one 5 A
  have hcount : Nat.card (Sylow 5 A) = 16 := by
    have hcheck : ∀ i < 17, ∀ j ∈ ([8,16] : List ℕ), i ∣ j → i % 5 = 1 → j ≤ i * 3 → i = 16 := by decide +kernel
    exact hcheck _ (by omega) r (by simp [hr]) hdiv hmod hbound
  obtain ⟨N, hn, hidx⟩ := quotient S hS (by omega)
  apply ThirtyParity.no_prime_quotient (by decide : Nat.Prime 5) h0 s _ hmem N hidx
  rw [show s.val.map _ = _ from heq]
  exact hone (by omega)

/-- For a genus-three surface with eight dividing the automorphism order,
five does not divide it. -/
theorem five_not_dvd (hg : genus ℂ FX = 3) (hd : 8 ∣ Nat.card B) :
    ¬ 5 ∣ Nat.card B := by
  rw [Nat.card_congr (autField (X := X)).toEquiv] at hd ⊢
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := FX)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [hg]; decide)
  rw [hg] at hgap
  have h40 : Nat.card A ≠ 40 := exclude hg (r := 8) (.inl rfl)
    [2,4,5,8,10,20,40] (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
  have h80 : Nat.card A ≠ 80 := exclude hg (r := 16) (.inr rfl)
    [2,4,5,8,10,16,20,40,80] (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
  have := Nat.card_pos (α := A)
  omega

end Paper60.SectionEight.ThirtyGenusThree
