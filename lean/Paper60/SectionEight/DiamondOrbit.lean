import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.SectionEight.CentralRamification

/-! # A central involution with ten fixed points in genus six

Each fixed point has orbit of length at most ten. In a group of order
divisible by twenty and greater than eighty, the triangle signature then
forces order 120 and a cyclic stabilizer of order twelve.
-/

namespace Paper60.SectionEight.DiamondOrbit

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork MulAction
open scoped Manifold ContDiff

/-- In the triangle signature, the two other indices must be two and three
in some order. The group order is therefore divisible by sixty. -/
private theorem signature {n a b c : ℕ} (hn : 80 < n) (hd : 20 ∣ n)
    (ha : 2 ≤ a ∧ a ∣ n) (hb : 2 ≤ b ∧ b ∣ n) (hc : c ∣ n)
    (hsmall : n / c ≤ 10) (hsum : n / a + n / b + n / c + 10 = n) :
    n = 120 ∧ c = 12 := by
  have lengths (m : ℕ) (hm : 2 ≤ m ∧ m ∣ n) :
      2 * (n / m) = n ∨ 3 * (n / m) = n ∨ 4 * (n / m) ≤ n := by
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | h
    · exact .inl (Nat.mul_div_cancel' hm.2)
    · exact .inr (.inl (Nat.mul_div_cancel' hm.2))
    · exact .inr (.inr ((Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_div_cancel' hm.2)))
  have h : n = 6 * (n / c + 10) := by
    have h₀ : 0 ≤ n / c := Nat.zero_le _
    rcases lengths a ha with h | h | h <;> rcases lengths b hb with k | k | k <;> omega
  have hn' : n = 100 ∨ n = 120 := by omega
  have hc' : n / c = 10 := by omega
  have hmul := Nat.div_mul_cancel hc
  rw [hc'] at hmul
  omega

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

local instance : MulAction B X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem small_orbit (w : B) (hc : w ∈ Subgroup.center B)
    (hfix : Nat.card {x : X | w x = x} = 10) (x : X) (hx : w x = x) :
    Nat.card B / Place.ramificationIdx E (place x) ≤ 10 := by
  classical
  have hsub : orbit B x ⊆ {y : X | w y = y} := by
    rintro y ⟨g, rfl⟩
    change (w * g) x = g x
    rw [← Subgroup.mem_center_iff.mp hc g, Diffeomorph.mul_apply, hx]
  have hf : Finite {y : X | w y = y} := Nat.finite_of_card_ne_zero (by omega)
  have hstab : Nat.card (stabilizer B x) = Place.ramificationIdx E (place x) := by
    rw [← card_stabilizer_eq_ramificationIdx]
    exact Nat.card_congr (Equiv.subtypeEquiv (autGal (X := X)).toEquiv
      fun u ↦ (autGal_mem_stabilizer_iff u x).symm)
  have ho := Nat.card_congr (orbitProdStabilizerEquivGroup B x)
  rw [Nat.card_prod, hstab] at ho
  rw [← ho, Nat.mul_div_cancel _ (Place.ramificationIdx_pos E (place x)),
    Nat.card_coe_set_eq, ← hfix, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub

/-- A genus-six surface with a central involution fixing ten points and
automorphism order divisible by twenty has at most eighty automorphisms,
unless there are 120 and one has order twelve. -/
theorem bound (hg : TauCeti.genus ℂ FX = 6) (w : B) (hw : orderOf w = 2)
    (hc : w ∈ Subgroup.center B) (hfix : Nat.card {x : X | w x = x} = 10)
    (h20 : 20 ∣ Nat.card B) :
    Nat.card B ≤ 80 ∨ (Nat.card B = 120 ∧ ∃ a : B, orderOf a = 12) := by
  rcases le_or_gt (Nat.card B) 80 with h | hn
  · exact .inl h
  right
  have hpos : 0 < Nat.card {x : X | w x = x} := by omega
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  let m := Place.ramificationIdx E (place x)
  have hsmall : Nat.card B / m ≤ 10 := small_orbit w hc hfix x hx
  have hm : 1 < m := by
    have hd := dvd_ramificationIdx_of_fixed w x hx
    rw [hw] at hd
    exact Nat.le_of_dvd (Place.ramificationIdx_pos E (place x)) hd
  have hcard : Nat.card A = Nat.card B := (Nat.card_congr (autField (X := X)).toEquiv).symm
  obtain ⟨γ, s, hs, hmem, hr⟩ := exists_branch_finset (X := X) (⊤ : Subgroup A)
  rw [Subgroup.card_top, hcard] at hs hr
  have hgen : 2 * (TauCeti.genus ℂ FX : ℚ) - 2 = 10 := by rw [hg]; norm_num
  rw [hgen] at hr
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ i ∈ e, 2 ≤ i ∧ i ∣ Nat.card B := by
    intro i hi
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hi
    exact hs Q (Finset.mem_val.mp hQ)
  have hme : m ∈ e := Multiset.mem_map.mpr
    ⟨_, Finset.mem_val.mpr (hmem (place x) hm), Place.ramificationIdxIn_eq_ramificationIdx rfl⟩
  obtain ⟨-, a, b, c, heq, hsum⟩ := three_of_branch (K := 10) he (by omega)
    (by decide) (by omega) hr
  have ha := he a (by rw [heq]; simp)
  have hb := he b (by rw [heq]; simp)
  have hcc := he c (by rw [heq]; simp)
  have hd := (he m hme).2
  have h : Nat.card B = 120 ∧ m = 12 := by
    rw [heq] at hme
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hme
    rcases hme with rfl | rfl | rfl
    · exact signature hn h20 hb hcc hd hsmall (by omega)
    · exact signature hn h20 ha hcc hd hsmall (by omega)
    · exact signature hn h20 ha hb hd hsmall hsum
  obtain ⟨u, hu⟩ := CentralRamification.exists_order_ramificationIdx (⊤ : Subgroup A) (place x)
  exact ⟨h.1, u, hu.trans h.2⟩

end Paper60.SectionEight.DiamondOrbit
