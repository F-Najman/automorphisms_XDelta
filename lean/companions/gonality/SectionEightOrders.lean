import SectionEightEtaResults
import CheckSectionEightCoverage

/-! # Matching proved orders to the individual subgroups of Section 8

Match the exact subgroups in the scan to the three lists, using the
generators and index in Table 1. This works even when two rows have
the same level, cardinality and genus.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open SectionEight IndependentWork.GenusEnumeration X0Batch NormalizerLean
open AlgebraicCurve ModularCurve Paper60.Specialization
local notation "Qb" => AlgebraicClosure ℚ

namespace Scan

def matchesTable (x : PairCode) (i : Fin 42) : Bool :=
  let r := Table1.entries i
  x.1 == r.level && x.2.2 * r.diamondIndex == x.1.totient &&
    x.2.1.testBit (r.unit₁ : ZMod r.level).val &&
    x.2.1.testBit (r.unit₂ : ZMod r.level).val &&
    x.2.1.testBit (r.unit₃ : ZMod r.level).val

def knownOrder (x : PairCode) : Bool :=
  decide (∃ i ∈ fullIndices, x.1 = (section8a.get i).N ∧ x.2.2 = x.1.totient ∧
    x.1 ∉ ({37,63,108} : Finset ℕ)) ||
  decide (∃ r ∈ section8b, x.1 = r.1 ∧ x.2.2 = 2) ||
  decide (∃ i ∈ TableOne.provedRows, matchesTable x i = true)

def remainingOrders := otherPairs.filter fun x => !knownOrder x
def afterOrders := openPairs.filter fun x => !knownOrder x

theorem order_partition :
    otherPairs.Nodup ∧ (otherPairs.filter knownOrder).length = 82 ∧
    remainingOrders.Nodup ∧ remainingOrders.length = 0 ∧
    afterOrders.Nodup ∧ afterOrders.length = 84 ∧
    ((openPairs.filter knownOrder).toFinset = (otherPairs.filter knownOrder).toFinset) := by
  decide +kernel

/-- Every nonexceptional order left by the scan is registered in the three lists. -/
theorem remainingOrders_eq_nil : remainingOrders = [] :=
  List.length_eq_zero_iff.mp order_partition.2.2.2.1

private theorem table_match {i : Fin 42} [NeZero (Table1.entries i).level] {m s : ℕ}
    (hv : validB (Table1.entries i).level m = true)
    (hc : Nat.card (maskSub m hv) = s)
    (he : matchesTable ((Table1.entries i).level,m,s) i = true) :
    (Table1.entries i).subgroup = maskSub m hv := by
  simp only [matchesTable, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨_,hi⟩,h₁⟩,h₂⟩,h₃⟩ := he
  apply Subgroup.eq_of_le_of_card_ge
  · exact sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr (neg_one_mem_maskSub hv))
      (Subgroup.zpowers_le.mpr (mem_maskSub.mpr h₁)))
      (Subgroup.zpowers_le.mpr (mem_maskSub.mpr h₂)))
      (Subgroup.zpowers_le.mpr (mem_maskSub.mpr h₃))
  · have h := (Table1.entries i).subgroup.card_mul_index
    have hpos : 0 < (Table1.entries i).diamondIndex :=
      (show ∀ j : Fin 42, 0 < (Table1.entries j).diamondIndex by decide +kernel) i
    rw [(Table1.indices i).1, card_units] at h
    rw [hc]
    exact (Nat.eq_of_mul_eq_mul_right hpos (hi.trans h.symm)).le

/-- The order on the ordinary Fourier field equals the modular count
outside the three exceptional ordinary levels. -/
private theorem known_top (ι : Qb →ₐ[ℚ] ℂ) (i : Fin 37) (hi : i ∈ fullIndices)
    (hne : (section8a.get i).N ∉ ({37,63,108} : Finset ℕ)) :
    let r := section8a.get i
    letI : NeZero r.N := ⟨r.pos.ne'⟩
    ∀ a, IsFourierModular r.N ⊤ ι a := by
  intro r a
  let : NeZero r.N := ⟨r.pos.ne'⟩
  by_contra ha
  have ht := (X0Aut.section8a_fourier ι r (List.get_mem section8a i)).2.2 ⟨a,ha⟩
  have hm := section8a_full_order i hi
  dsimp only at hm
  rw [ite_eq_right hne] at hm
  have hp : 0 < r.modular :=
    (show ∀ j : Fin 37, 0 < (section8a.get j).modular by decide +kernel) i
  exact (by omega : ¬ 2 * r.modular ≤ r.modular) (ht.trans hm.le)

theorem knownOrder_sound (ι : Qb →ₐ[ℚ] ℂ) {n m s : ℕ} [NeZero n]
    (h : (n,m,s) ∈ remainingPairs) (hk : knownOrder (n,m,s) = true)
    (hv : validB n m = true) : ∀ a, IsFourierModular n (maskSub m hv) ι a := by
  obtain ⟨h1,_,_,hs,hc,_,hne⟩ := eligible_remaining h
  simp only [knownOrder, Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with (⟨i,hi,hn,ht,hex⟩ | ⟨r,hr,hn,hsz⟩) | ⟨i,hi,he⟩
  · have heq : maskSub m hv = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hc.trans (ht.trans (card_units n).symm))
    rw [heq]
    subst n
    exact known_top ι i hi hex
  · have heq : pmOne n = maskSub m hv := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hs)
      rw [hc, hsz]
      exact (card_pmOne (N := n) (by omega)).ge
    rw [← heq]
    subst n
    exact (section8b_fourier ι (N := r.1) (m := r.2) hr).2
  · have hn : n = (Table1.entries i).level := by
      simp only [matchesTable, Bool.and_eq_true, beq_iff_eq] at he
      exact he.1.1.1.1
    subst n
    have heq := table_match hv hc he
    rw [← heq] at hne ⊢
    intro a
    by_contra ha
    exact hne ((TableOne.geometric_classification ι i hi).mp ⟨a,ha⟩)

/-- The order certificates also give modularity in the analytic realization. -/
theorem knownOrder_both {n m s : ℕ} [NeZero n]
    (h : (n,m,s) ∈ remainingPairs) (hk : knownOrder (n,m,s) = true)
    (hv : validB n m = true) : both n (maskSub m hv) := by
  obtain ⟨_,_,_,_,_,hg,_⟩ := eligible_remaining h
  exact ⟨(fourier_all_modular_iff n _ IsAlgClosed.lift hg).mp
    (knownOrder_sound _ h hk hv), fun ι => knownOrder_sound ι h hk hv⟩

def positiveCap (n : ℕ) := if n = 37 ∨ n = 63 then 2 else if n = 108 then 1 else 0

private theorem positive_set (n : ℕ) [NeZero n] :
    ∃ C : Finset (Subgroup (ZMod n)ˣ), C.card ≤ positiveCap n ∧
      ∀ H, positive n H → H ∈ C := by
  classical
  by_cases a : n = 37
  · subst n
    refine ⟨{⊤,delta37}, (Finset.card_insert_le _ _).trans (by simp [positiveCap]), ?_⟩
    intro H h
    simpa [positive, isExceptionalLevel_iff] using h
  by_cases b : n = 63
  · subst n
    refine ⟨{⊤,delta63}, (Finset.card_insert_le _ _).trans (by simp [positiveCap]), ?_⟩
    intro H h
    simpa [positive, isExceptionalLevel_iff] using h
  by_cases c : n = 108
  · subst n
    refine ⟨{⊤}, by simp [positiveCap], ?_⟩
    intro H h
    simpa [positive, isExceptionalLevel_iff] using h
  refine ⟨∅, Nat.zero_le _, ?_⟩
  intro H h
  simp [positive, isExceptionalLevel_iff, a, b, c] at h

def atLevel (xs : List PairCode) (n : ℕ) := (xs.filter fun x => x.1 == n).toFinset

def afterOrdersAt := atLevel afterOrders

/-- Count subgroups via a cover of the complement. This avoids inferring
a lower bound by adding together possibly overlapping proofs. -/
theorem count_level_of_cover (xs : List PairCode) {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200)
    (keep : ∀ {m s}, (n,m,s) ∈ openPairs → ∀ hv : validB n m = true,
      ¬ both n (maskSub m hv) → (n,m,s) ∈ xs) :
    genusTwoCount n ≤ countWith both n +
      (positiveCap n + (atLevel xs n).card) := by
  classical
  let G := Subgroup (ZMod n)ˣ
  let E := {H : G // (-1 : (ZMod n)ˣ) ∈ H ∧
    ∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)}
  let A := {x : E // both n x.val}
  let B := {x : E // ¬ both n x.val}
  obtain ⟨C,hC,hpos⟩ := positive_set n
  let decode (t : PairCode) : G := if hv : validB n t.2.1 = true then maskSub _ hv else ⊤
  let U := C ∪ (atLevel xs n).image decode
  have covers (x : B) : x.val.val ∈ U := by
    apply Finset.mem_union.mpr
    by_cases he : positive n x.val.val
    · exact .inl (hpos _ he)
    right
    obtain ⟨m,s,hm,hv,hx⟩ := listed_of_not_both h1 h2 _ x.val.2.1 x.val.2.2.choose_spec he x.2
    exact Finset.mem_image.mpr ⟨(n,m,s),List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨keep hm hv (by rw [hx]; exact x.2),beq_self_eq_true _⟩), by simpa [decode,hv] using hx⟩
  have hb : Nat.card B ≤ positiveCap n + (atLevel xs n).card := by
    let f : B → ↥U := fun x => ⟨x.val.val,covers x⟩
    have hi : Function.Injective f := by
      intro x y he
      have h := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext h)
    refine (Nat.card_le_card_of_injective f hi).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hC Finset.card_image_le)
  have ha : Nat.card A ≤ countWith both n := by
    unfold countWith
    refine Nat.card_le_card_of_injective (fun x : A =>
      ⟨x.val.val,x.val.2.1,x.val.2.2,inferInstance,x.2⟩) ?_
    intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  change Nat.card E ≤ _
  rw [Nat.card_congr (Equiv.sumCompl (fun x : E => both n x.val)).symm, Nat.card_sum]
  exact Nat.add_le_add ha hb

theorem keep_after_orders {n m s : ℕ} [NeZero n] (hm : (n,m,s) ∈ openPairs)
    (hv : validB n m = true) (hn : ¬ both n (maskSub m hv)) : (n,m,s) ∈ afterOrders := by
  have hr := (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  have hk : knownOrder (n,m,s) ≠ true := fun hk => hn (knownOrder_both hr hk hv)
  exact List.mem_filter.mpr ⟨hm, by simp [hk]⟩

theorem count_of_cover (xs : List PairCode) (k : ℕ)
    (keep : ∀ {n m s : ℕ} [NeZero n], (n,m,s) ∈ openPairs → ∀ hv : validB n m = true,
      ¬ both n (maskSub m hv) → (n,m,s) ∈ xs)
    (cost : (∑ n ∈ Finset.Icc 13 200, (positiveCap n + (atLevel xs n).card)) = k) :
    1449 - k ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n := by
  have h : (∑ n ∈ Finset.Icc 13 200, genusTwoCount n) ≤
      ∑ n ∈ Finset.Icc 13 200, (countWith both n + (positiveCap n + (atLevel xs n).card)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    let : NeZero n := ⟨by omega⟩
    exact count_level_of_cover xs h1 h2 (fun h => keep h)
  rw [pointCount_coverage.1, Finset.sum_add_distrib, cost] at h
  omega

theorem order_count_level {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200) :
    genusTwoCount n ≤ countWith both n + (positiveCap n + (afterOrdersAt n).card) :=
  count_level_of_cover afterOrders h1 h2 keep_after_orders

theorem exceptional_and_open_count :
    (∑ n ∈ Finset.Icc 13 200, (positiveCap n + (afterOrdersAt n).card)) = 89 := by
  decide +kernel

/-- Of 1,449 eligible pairs, at least 1,360 have all automorphisms
modular in both realizations. This includes separate order proofs. -/
theorem both_count_after_orders :
    1360 ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n :=
  count_of_cover afterOrders 89 keep_after_orders exceptional_and_open_count

end Scan

open Scan

def ExclusionOn (xs : List PairCode) (ι : Qb →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n m s : ℕ) [NeZero n], (n,m,s) ∈ xs →
    ∀ (hv : validB n m = true) a, IsFourierModular n (maskSub m hv) ι a

private theorem remove_known (ι : Qb →ₐ[ℚ] ℂ) (xs : List PairCode)
    (hx : ∀ x ∈ xs, x ∈ remainingPairs) :
    ExclusionOn xs ι ↔ ExclusionOn (xs.filter fun x => !knownOrder x) ι := by
  constructor
  · intro h n m s _ hm
    exact h n m s (List.mem_filter.mp hm).1
  · intro h n m s _ hm
    by_cases hk : knownOrder (n,m,s) = true
    · exact knownOrder_sound ι (hx _ hm) hk
    · exact h n m s (List.mem_filter.mpr ⟨hm, by simp [hk]⟩)

/-- 84 subgroups suffice unconditionally, after matching 82 nonexceptional
orders and removing the five positive cases in the earlier scan. -/
theorem theorem11_iff_after_orders (ι : Qb →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ ExclusionOn afterOrders ι :=
  (theorem11_iff_open ι).trans (remove_known ι openPairs fun _ h =>
    (List.mem_filter.mp (List.mem_filter.mp h).1).1)

/-- Conditional on the remaining trace tests and the norm difference,
the exclusion step has no rows left (`remainingOrders_eq_nil`). -/
theorem theorem11_iff_remaining_orders (ι : Qb →ₐ[ℚ] ℂ)
    (ht : OpenTraces) (hd : DifferenceInput) :
    AnalyticTheorem11 ↔ ExclusionOn remainingOrders ι :=
  (theorem11_iff_other_after_eta ι ht hd).trans
    (remove_known ι otherPairs fun _ h => (List.mem_filter.mp h).1)

#print axioms Scan.order_partition
#print axioms Scan.remainingOrders_eq_nil
#print axioms Scan.knownOrder_sound
#print axioms Scan.both_count_after_orders
#print axioms theorem11_iff_after_orders
#print axioms theorem11_iff_remaining_orders
end Paper60.OggPort
