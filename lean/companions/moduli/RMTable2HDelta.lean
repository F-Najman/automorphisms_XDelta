import RMTable2Exhaustive

/-! # The 58 curves with `h_Δ ≠ h(N)` among the 1449 curves with `13 ≤ N ≤ 200`, `g_Δ ≥ 2`

Manuscript `main.tex` (fd7834f), line 796: "Among the 1449 curves with N ≤ 200 there are 58 with
h_Δ ≠ h(N), and for 28 of them Nor(Γ_Δ(N)) is not contained in Nor(Γ₀(N))."

`h_Δ ≠ h(N)` iff one of the conditions i)–iii) of §10 holds (`hDelta_eq_hPart_iff'`), which are
finite conditions on the residue mask of `Δ`; they can only hold at the 16 levels of
`specialLevels`. At these levels the certified subgroup list (`GenusEnumeration.enumL`) is counted
in the kernel. (The count 1449 is `GenusEnumeration.result`.)
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open NormalizerLean Paper60.IndependentWork.GenusEnumeration

/-- Every residue in the mask is `±1` modulo `p`. -/
def pmB (N m p : ℕ) : Bool :=
  (List.range N).all fun d => !m.testBit d || d % p == 1 % p || (d + 1) % p == 0

/-- The conditions i)–iii) of §10 (for `N ≤ 200`) on a mask. -/
def condB (N m : ℕ) : Bool :=
  [5, 7, 11, 13].any (fun p => N % (p * p) == 0 && pmB N m p) ||
    (N % 81 == 0 && pmB N m 9) || (N % 256 == 0 && pmB N m 8)

section Bridge

variable {N : ℕ} [NeZero N]

theorem isPmOneMod_iff (p : ℕ) [NeZero p] (d : (ZMod N)ˣ) :
    IsPmOneMod p d ↔ (d : ZMod N).val % p = 1 % p ∨ ((d : ZMod N).val + 1) % p = 0 := by
  unfold IsPmOneMod
  rw [ZMod.cast_eq_val, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', eq_neg_iff_add_eq_zero,
    ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem forall_pm_iff {m : ℕ} (hv : validB N m = true) (p : ℕ) [NeZero p] :
    (∀ d ∈ maskSub m hv, IsPmOneMod p d) ↔ pmB N m p = true := by
  simp only [pmB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  constructor
  · intro h d hd
    by_cases hb : m.testBit d = true
    · have hc := validB_cop hv hd hb
      have hmem : ZMod.unitOfCoprime d hc ∈ maskSub m hv := by
        rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hd]; exact hb
      have h' := (isPmOneMod_iff p _).mp (h _ hmem)
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hd] at h'
      rcases h' with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · exact Or.inl (Or.inl (by simpa using hb))
  · intro h d hd
    rw [isPmOneMod_iff]
    rcases h _ (ZMod.val_lt _) with (h' | h') | h'
    · rw [mem_maskSub.mp hd] at h'; exact absurd h' (by decide)
    · exact Or.inl h'
    · exact Or.inr h'

/-- `h_Δ ≠ h(N)` on a mask, for `N ≤ 200`. -/
theorem hDelta_ne_iff {m : ℕ} (hv : validB N m = true) (hN : N ≤ 200) :
    hDelta N (maskSub m hv) ≠ hPart N ↔ condB N m = true := by
  rw [ne_eq, hDelta_eq_hPart_iff', not_not]
  haveI : NeZero 9 := ⟨by norm_num⟩
  haveI : NeZero 8 := ⟨by norm_num⟩
  have h5 : NeZero 5 := ⟨by norm_num⟩
  have h7 : NeZero 7 := ⟨by norm_num⟩
  have h11 : NeZero 11 := ⟨by norm_num⟩
  have h13 : NeZero 13 := ⟨by norm_num⟩
  simp only [condB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_cons,
    List.any_nil, Bool.or_false]
  rw [← forall_pm_iff hv 9, ← forall_pm_iff hv 8, ← forall_pm_iff hv 5, ← forall_pm_iff hv 7,
    ← forall_pm_iff hv 11, ← forall_pm_iff hv 13]
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have e81 : (3 ^ 4 ∣ N ↔ N % 81 = 0) := by rw [Nat.dvd_iff_mod_eq_zero]; norm_num
  have e256 : (2 ^ 8 ∣ N ↔ N % 256 = 0) := by rw [Nat.dvd_iff_mod_eq_zero]; norm_num
  rw [e81, e256, or_assoc]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨p, hp, h5p, hpN, hpm⟩
    have hle : p ^ 2 ≤ N := Nat.le_of_dvd hN0 hpN
    have hp15 : p < 15 := by nlinarith
    have hpN' : N % (p * p) = 0 := by rw [← pow_two]; exact Nat.mod_eq_zero_of_dvd hpN
    interval_cases p
    all_goals first
      | omega
      | tauto
  · rintro (⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩)
    · exact ⟨5, by norm_num, le_refl _, by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero h, hm⟩
    · exact ⟨7, by norm_num, by norm_num, by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero h, hm⟩
    · exact ⟨11, by norm_num, by norm_num, by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero h, hm⟩
    · exact ⟨13, by norm_num, by norm_num, by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero h, hm⟩

end Bridge

/-- The number of signed subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ` with `g_Δ ≥ 2` and `h_Δ ≠ h(N)`. -/
noncomputable def hDeltaCount (N : ℕ) : ℕ :=
  Nat.card {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
    (∃ _ : (gammaDelta N Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta N Δ)) ∧
    ∃ _ : NeZero N, hDelta N Δ ≠ hPart N}

/-- The certified count at one level. -/
def countH (N : ℕ) : ℕ := ((enumL N).filter fun e => genusTwoB N e.1 e.2 && condB N e.1).length

theorem hDeltaCount_eq (N : ℕ) (h13 : 13 ≤ N) (h200 : N ≤ 200) : hDeltaCount N = countH N := by
  haveI : NeZero N := ⟨by omega⟩
  have hc := checkB_of_levelOK (levelOK_of_mem h13 h200)
  set l := (enumL N).filter fun e => genusTwoB N e.1 e.2 && condB N e.1
  have hnd : l.Nodup := (checkB_nodup hc).filter _
  have hmem : ∀ {e}, e ∈ l ↔ e ∈ enumL N ∧ genusTwoB N e.1 e.2 = true ∧ condB N e.1 = true := by
    intro e; simp [l, List.mem_filter]
  have hcard : Nat.card {e // e ∈ l} = l.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => List.mem_toFinset.symm)
  rw [hDeltaCount, countH, ← hcard]
  symm
  let F : {e // e ∈ l} → {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
      (∃ _ : (gammaDelta N Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta N Δ)) ∧
      ∃ _ : NeZero N, hDelta N Δ ≠ hPart N} := fun e =>
    ⟨maskSub e.1.1 (checkB_valid hc (hmem.mp e.2).1), neg_one_mem_maskSub _,
      ⟨inferInstance, by
        rw [two_le_genus_maskSub_iff, ← checkB_size hc (hmem.mp e.2).1]
        exact (hmem.mp e.2).2.1⟩,
      ⟨inferInstance, (hDelta_ne_iff _ h200).mpr (hmem.mp e.2).2.2⟩⟩
  refine Nat.card_eq_of_bijective F ⟨fun e e' hee => ?_, fun Δ => ?_⟩
  · have h1 := maskSub_injective _ _ (congrArg Subtype.val hee)
    have h2 : e.1.2 = e'.1.2 := by
      rw [checkB_size hc (hmem.mp e.2).1, checkB_size hc (hmem.mp e'.2).1, h1]
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨e, he, hv, heq⟩ := checkB_complete hc (by omega) Δ.1 Δ.2.1
    obtain ⟨-, ⟨_, hg0⟩, ⟨_, hd0⟩⟩ := Δ.2
    have hg : 2 ≤ Analytic.genus (gammaDelta N (maskSub e.1 hv)) := by rw [heq]; exact hg0
    have hd : hDelta N (maskSub e.1 hv) ≠ hPart N := by rw [heq]; exact hd0
    rw [two_le_genus_maskSub_iff, ← checkB_size hc he] at hg
    exact ⟨⟨e, hmem.mpr ⟨he, hg, (hDelta_ne_iff hv h200).mp hd⟩⟩, Subtype.ext heq⟩

theorem condB_of_not_special {N m : ℕ} (hN0 : 0 < N) (hN : N ≤ 200) (hs : N ∉ specialLevels) :
    condB N m = false := by
  have key : (List.range 201).all (fun n => n == 0 || specialLevels.contains n ||
      (n % 25 != 0 && n % 49 != 0 && n % 121 != 0 && n % 169 != 0 && n % 81 != 0 &&
        n % 256 != 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.contains_iff_mem, beq_iff_eq] at key
  rcases key N (by omega) with (h0 | h0) | ⟨⟨⟨⟨⟨h25, h49⟩, h121⟩, h169⟩, h81⟩, h256⟩
  · omega
  · exact absurd h0 hs
  simp [condB, h25, h49, h121, h169, h81, h256]

theorem countH_of_not_special {N : ℕ} (hN0 : 0 < N) (hN : N ≤ 200) (hs : N ∉ specialLevels) :
    countH N = 0 := by
  simp [countH, condB_of_not_special hN0 hN hs]

set_option maxHeartbeats 0 in
theorem countH_special : (specialLevels.map countH).sum = 58 := by decide +kernel

/-- **58 curves with `h_Δ ≠ h(N)`**: among the signed subgroups with `13 ≤ N ≤ 200` and
`g_Δ ≥ 2` (1449 in all, `GenusEnumeration.result`), exactly 58 have `h_Δ ≠ h(N)`. -/
theorem hDeltaCount_sum : ∑ N ∈ Finset.Icc 13 200, hDeltaCount N = 58 := by
  have h1 : ∑ N ∈ Finset.Icc 13 200, hDeltaCount N = ∑ N ∈ Finset.Icc 13 200, countH N :=
    Finset.sum_congr rfl fun N hN => by
      have := Finset.mem_Icc.mp hN; exact hDeltaCount_eq N this.1 this.2
  have hsub : specialLevels.toFinset ⊆ Finset.Icc 13 200 := by decide
  have h2 : ∑ N ∈ Finset.Icc 13 200, countH N = ∑ N ∈ specialLevels.toFinset, countH N := by
    refine (Finset.sum_subset hsub fun N hN hns => ?_).symm
    exact countH_of_not_special (by have := (Finset.mem_Icc.mp hN).1; omega)
      (Finset.mem_Icc.mp hN).2 (by simpa using hns)
  rw [h1, h2, List.sum_toFinset _ (by decide)]
  exact countH_special

end Paper60.RMTable2

#print axioms Paper60.RMTable2.hDeltaCount_eq
#print axioms Paper60.RMTable2.hDeltaCount_sum
