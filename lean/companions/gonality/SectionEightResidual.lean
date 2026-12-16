import SectionSevenReduction

/-! # Counting the remaining inputs to Theorem 1.1

The 673 complete tests exclude all five exceptional pairs. All five are
known, so they too can be removed from the finite exclusion problem.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionEight
open IndependentWork.GenusEnumeration

noncomputable section

variable {N : ℕ} [NeZero N]

def fullTest (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) : Prop := passesFull H
def positive (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) : Prop := IsExceptionalLevel n H
def residual (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) : Prop :=
  ¬ IsExceptionalLevel n H ∧ ¬ passesFull H

theorem small_test_count : 673 ≤ ∑ n ∈ Finset.Icc 13 200, countWith fullTest n := by
  rw [← small_point_count_with_105]
  apply Finset.sum_le_sum
  intro n hn
  have hpos := (Finset.mem_Icc.mp hn).1
  let : NeZero n := ⟨by omega⟩
  have step {k : ℕ} [NeZero k] (hk : k ∈ smallLevels) :
      countWith passesEither k ≤ countWith fullTest k := by
    unfold countWith
    refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance, ?_⟩) ?_
    · obtain ⟨p, hp, hg, ht⟩ := δ.2.2.2.choose_spec
      exact ⟨p, hp, hg, Or.inl ⟨cm_small k hk δ.val δ.2.1, ht⟩⟩
    · intro _ _ he
      have hv := congrArg Subtype.val he
      exact Subtype.ext hv
  split
  · next he =>
    subst n
    exact level105_either.trans (step mem_smallLevels_105)
  · split
    · next hm =>
      exact ((pointCount_le_strict n).trans (strict_le_either n)).trans (step hm)
    · exact Nat.zero_le _

private abbrev eligible (n : ℕ) (H : Subgroup (ZMod n)ˣ) : Prop :=
  (-1 : (ZMod n)ˣ) ∈ H ∧ ∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)

private def posPair (H : Subgroup (ZMod N)ˣ) (hs : -1 ∈ H) (he : IsExceptionalLevel N H) :
    {H : Subgroup (ZMod N)ˣ // -1 ∈ H ∧ (∃ _ : (gammaDelta N H).FiniteIndex,
      2 ≤ Analytic.genus (gammaDelta N H)) ∧ ∃ _ : NeZero N, positive N H} :=
  ⟨H, hs, ⟨inferInstance, exceptional_genus N H he⟩, inferInstance, he⟩

private theorem two_known (H : Subgroup (ZMod N)ˣ) (hs : -1 ∈ H) (hn : H ≠ ⊤)
    (ht : IsExceptionalLevel N ⊤) (he : IsExceptionalLevel N H) : 2 ≤ countWith positive N := by
  let f : Bool → {H : Subgroup (ZMod N)ˣ // -1 ∈ H ∧ (∃ _ : (gammaDelta N H).FiniteIndex,
      2 ≤ Analytic.genus (gammaDelta N H)) ∧ ∃ _ : NeZero N, positive N H} :=
    fun b => if b then posPair H hs he else posPair ⊤ (Subgroup.mem_top _) ht
  have hf : Function.Injective f := by
    intro b c h
    have hh := congrArg Subtype.val h
    cases b <;> cases c <;> first | rfl | exact (hn hh).elim | exact (hn hh.symm).elim
  rw [show 2 = Nat.card Bool by rw [Nat.card_eq_fintype_card]; rfl]
  exact Nat.card_le_card_of_injective f hf

theorem small_positive_count : 5 ≤ ∑ n ∈ Finset.Icc 13 200, countWith positive n := by
  have h37 : 2 ≤ countWith positive 37 :=
    two_known delta37 neg_one_mem_delta37 (by
      intro h; have := delta37_index; rw [h, Subgroup.index_top] at this; omega)
      (by simp [IsExceptionalLevel, Paper60.exceptionalLevels])
      (by simp [IsExceptionalLevel, Paper60.exceptionalLevels])
  have h63 : 2 ≤ countWith positive 63 :=
    two_known delta63 neg_one_mem_delta63 (by
      intro h; have := delta63_index; rw [h, Subgroup.index_top] at this; omega)
      (by simp [IsExceptionalLevel, Paper60.exceptionalLevels])
      (by simp [IsExceptionalLevel, Paper60.exceptionalLevels])
  have h108 : 1 ≤ countWith positive 108 := by
    unfold countWith
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨⟨⊤, Subgroup.mem_top _, ⟨inferInstance, exceptional_genus 108 ⊤ (by
      simp [IsExceptionalLevel, Paper60.exceptionalLevels])⟩, inferInstance, by
      simp [positive, IsExceptionalLevel, Paper60.exceptionalLevels]⟩⟩, inferInstance⟩
  have hs : ({37, 63, 108} : Finset ℕ) ⊆ Finset.Icc 13 200 := by decide +kernel
  apply le_trans _ (Finset.sum_le_sum_of_subset hs)
  simp only [Finset.sum_insert (by decide : (37 : ℕ) ∉ ({63, 108} : Finset ℕ)),
    Finset.sum_insert (by decide : (63 : ℕ) ∉ ({108} : Finset ℕ)), Finset.sum_singleton]
  omega

theorem counts_le (n : ℕ) [NeZero n] :
    countWith fullTest n + countWith positive n + countWith residual n ≤ genusTwoCount n := by
  let G := Subgroup (ZMod n)ˣ
  let A := {H : G // (-1 : (ZMod n)ˣ) ∈ H ∧
    (∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)) ∧
    ∃ _ : NeZero n, fullTest n H}
  let B := {H : G // (-1 : (ZMod n)ˣ) ∈ H ∧
    (∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)) ∧
    ∃ _ : NeZero n, positive n H}
  let C := {H : G // (-1 : (ZMod n)ˣ) ∈ H ∧
    (∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)) ∧
    ∃ _ : NeZero n, residual n H}
  let E := {H : G // eligible n H}
  let a : A → E := fun h => ⟨h.val, h.2.1, h.2.2.1⟩
  let b : B → E := fun h => ⟨h.val, h.2.1, h.2.2.1⟩
  let c : C → E := fun h => ⟨h.val, h.2.1, h.2.2.1⟩
  have ab (x : A) (y : B) : a x ≠ b y := by
    intro h
    have hxy : x.val = y.val := congrArg Subtype.val h
    have hpass := x.2.2.2.choose_spec
    have hgen : 2 ≤ Analytic.genus (gammaDelta n x.val) := x.2.2.1.choose_spec
    have hall := (both_of_full x.val x.2.1 hgen hpass).2 IsAlgClosed.lift
    have hex : IsExceptionalLevel n x.val := (congrArg (IsExceptionalLevel n) hxy).mpr
      y.2.2.2.choose_spec
    obtain ⟨u, hu⟩ := (fourier_exceptional n x.val IsAlgClosed.lift hex).1
    exact hu (hall u)
  have ac (x : A) (z : C) : a x ≠ c z := by
    intro h
    have hxy : x.val = z.val := congrArg Subtype.val h
    exact z.2.2.2.choose_spec.2 ((congrArg (fullTest n) hxy).mp x.2.2.2.choose_spec)
  have bc (y : B) (z : C) : b y ≠ c z := by
    intro h
    have hxy : y.val = z.val := congrArg Subtype.val h
    exact z.2.2.2.choose_spec.1 ((congrArg (positive n) hxy).mp y.2.2.2.choose_spec)
  let f : (A ⊕ B) ⊕ C → E := Sum.elim (Sum.elim a b) c
  have hf : Function.Injective f := by
    rintro ((x|x)|x) ((y|y)|y) h
    · have h' := congrArg Subtype.val h
      exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h')
    · exact (ab _ _ h).elim
    · exact (ac _ _ h).elim
    · exact (ab _ _ h.symm).elim
    · have h' := congrArg Subtype.val h
      exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h')
    · exact (bc _ _ h).elim
    · exact (ac _ _ h.symm).elim
    · exact (bc _ _ h.symm).elim
    · have h' := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext h')
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_sum] at h
  exact h

theorem residual_count_le : (∑ n ∈ Finset.Icc 13 200, countWith residual n) ≤ 771 := by
  have h : (∑ n ∈ Finset.Icc 13 200,
      (countWith fullTest n + countWith positive n + countWith residual n)) ≤ 1449 := by
    rw [← pointCount_coverage.1]
    refine Finset.sum_le_sum fun n hn => ?_
    have hl := (Finset.mem_Icc.mp hn).1
    let : NeZero n := ⟨by omega⟩
    exact counts_le n
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have := small_positive_count
  have := small_test_count
  omega

#print axioms small_test_count
#print axioms small_positive_count
#print axioms residual_count_le

end
end Paper60.OggPort.Scan
