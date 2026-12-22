import RMTable2Exhaustive

/-! # Table 2 lists exactly 28 curves

The pairs `(N, Δ)` with `1 ≤ N ≤ 200`, `-1 ∈ Δ`, `g_Δ ≥ 2` and `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))` are
exactly the 28 rows of Table 2, and the rows are pairwise distinct.

Manuscript `main.tex` (fd7834f), line 839: "In Table 2 we list the 28 curves X_Δ(N) with
N ≤ 200 and g_Δ ≥ 2 for which Nor(Γ_Δ(N)) is not contained in the normalizer of Γ₀(N)."
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open NormalizerLean NormalizerLean.Table2 Paper60.IndependentWork.GenusEnumeration

/-- The defining property of the curves of Table 2. -/
def IsTable2Curve (p : Σ n : ℕ, Subgroup (ZMod n)ˣ) : Prop :=
  0 < p.1 ∧ p.1 ≤ 200 ∧ (-1 : (ZMod p.1)ˣ) ∈ p.2 ∧
    (∃ _ : (gammaDelta p.1 p.2).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta p.1 p.2)) ∧
    ¬ NormG (GammaDeltaR p.1 p.2) ≤ Norm0 p.1

theorem level_le_200 (i : Fin 28) : (entries i).level ≤ 200 := by
  fin_cases i <;> decide

/-- **Table 2 is exactly the list of curves with `N ≤ 200`, `g_Δ ≥ 2` and
`Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`.** -/
theorem isTable2Curve_iff (p : Σ n : ℕ, Subgroup (ZMod n)ˣ) :
    IsTable2Curve p ↔ ∃ i : Fin 28, p = rowSigma i := by
  constructor
  · rintro ⟨h0, h200, hs, ⟨_, hg⟩, hnor⟩
    obtain ⟨N, Δ⟩ := p
    haveI : NeZero N := ⟨h0.ne'⟩
    exact exhaustive h200 Δ hs hg hnor
  · rintro ⟨i, rfl⟩
    letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
    refine ⟨Nat.pos_of_ne_zero (entries i).level_ne_zero, level_le_200 i, neg_one_mem i,
      ⟨(inferInstance : (gammaDelta (entries i).level (entries i).subgroup).FiniteIndex), ?_⟩,
      (NormalizerLean.Table2.indices i).2.2⟩
    change 2 ≤ Analytic.genus (gammaDelta (entries i).level (entries i).subgroup)
    rw [genus_eq i]
    exact two_le_genusColumn i

/-- The residues of a pair `(N, Δ)`. -/
def resSet (p : Σ n : ℕ, Subgroup (ZMod n)ˣ) : Set ℕ :=
  {n | n < p.1 ∧ ∃ u ∈ p.2, (u : ZMod p.1).val = n}

theorem mem_resSet_rowSigma (i : Fin 28) (n : ℕ) :
    n ∈ resSet (rowSigma i) ↔ n < (entries i).level ∧ (rowMask (entries i)).testBit n = true := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  have key : ∀ n < (entries i).level, (∃ u ∈ (entries i).subgroup,
      (u : ZMod (entries i).level).val = n) ↔ (rowMask (entries i)).testBit n = true := by
    intro n hn
    rw [← maskSub_eq i]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_maskSub.mp hu
    · intro hb
      have hc := validB_cop (mask_valid i) hn hb
      refine ⟨ZMod.unitOfCoprime n hc, ?_, ?_⟩
      · rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
        exact hb
      · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  exact ⟨fun ⟨hn, h⟩ => ⟨hn, (key n hn).mp h⟩, fun ⟨hn, h⟩ => ⟨hn, (key n hn).mpr h⟩⟩

set_option maxHeartbeats 0 in
private theorem rows_distinct : ∀ i j : Fin 28, (entries i).level = (entries j).level →
    (Finset.range (entries i).level).filter (fun n => (rowMask (entries i)).testBit n = true) =
      (Finset.range (entries j).level).filter (fun n => (rowMask (entries j)).testBit n = true) →
    i = j := by
  decide +kernel

/-- The 28 rows are pairwise distinct curves. -/
theorem rowSigma_injective : Function.Injective rowSigma := by
  intro i j hij
  refine rows_distinct i j (congrArg Sigma.fst hij) ?_
  ext n
  have h := Set.ext_iff.mp (congrArg resSet hij) n
  rw [mem_resSet_rowSigma, mem_resSet_rowSigma] at h
  simpa only [Finset.mem_filter, Finset.mem_range] using h

/-- **There are exactly 28 curves with `N ≤ 200`, `g_Δ ≥ 2` and `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`.** -/
theorem card_table2Curves : Nat.card {p : Σ n : ℕ, Subgroup (ZMod n)ˣ // IsTable2Curve p} = 28 := by
  have e : {p : Σ n : ℕ, Subgroup (ZMod n)ˣ // IsTable2Curve p} ≃ Set.range rowSigma :=
    Equiv.subtypeEquivRight fun p => by
      rw [isTable2Curve_iff, Set.mem_range]
      exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [Nat.card_congr e, Nat.card_range_of_injective rowSigma_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Paper60.RMTable2

#print axioms Paper60.RMTable2.isTable2Curve_iff
#print axioms Paper60.RMTable2.rowSigma_injective
#print axioms Paper60.RMTable2.card_table2Curves
