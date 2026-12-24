import RMTable2Genus
import NormalizerDelta.SIota

/-! # Table 2: the column `i_Δ s_Δ` at the levels with `4 ∤ N` and `9 ∤ N`

`s_Δ` (`NormalizerLean.sDelta`) is the number of elements of `Nor(Γ₀(N))/Γ̄₀(N)` that normalize
`Γ̄_Δ(N)`, so `i_Δ s_Δ` is the number of automorphisms of `X_Δ(N)` induced by
`Nor(Γ₀(N)) ∩ Nor(Γ_Δ(N))` (manuscript `main.tex` fd7834f, Corollary 10.4 `cor:order`, line
750, and the paragraph before Table 2, line 839: "The column i_Δ s_Δ gives the number of
automorphisms induced by the normalizer of Γ₀(N), in the notation of Corollary 10.4").

For `4 ∤ N`, `9 ∤ N` we have `s_Δ = #{Q ∥ N : ι_Q(Δ) = Δ}` (`NormalizerLean.sDelta_eq_sIota'`,
which needs no hypothesis on `h_Δ`), and the right side is a finite computation on the residue
mask of `Δ`. This covers the 17 rows at levels `49, 50, 75, 98, 121, 125, 147, 150, 169, 175`.
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open NormalizerLean NormalizerLean.Table2 Paper60.IndependentWork.GenusEnumeration

/-- `ι_Q(Δ) = Δ` on a residue mask. -/
def iotaB (N m Q : ℕ) : Bool :=
  (List.range N).all fun u => !(Nat.gcd u N == 1) ||
    (m.testBit u == (List.range N).any fun e =>
      m.testBit e && u * e % Q == 1 % Q && u % (N / Q) == e % (N / Q))

/-- `#{Q ∥ N : ι_Q(Δ) = Δ}` on a residue mask. -/
def sIotaB (N m : ℕ) : ℕ :=
  ((List.range (N + 1)).filter fun Q =>
    decide (0 < Q) && N % Q == 0 && Nat.gcd Q (N / Q) == 1 && iotaB N m Q).length

section Bridge

variable {N : ℕ} [NeZero N]

private theorem isIota_iff (Q : ℕ) (d u : (ZMod N)ˣ) :
    IsIota N Q d u ↔ (u : ZMod N).val * (d : ZMod N).val % Q = 1 % Q ∧
      (u : ZMod N).val % (N / Q) = (d : ZMod N).val % (N / Q) := by
  unfold IsIota
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.cast_eq_val, ← Nat.cast_mul,
    ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff']

private theorem forall_units_iff' (P : ℕ → Prop) :
    (∀ u : (ZMod N)ˣ, P (u : ZMod N).val) ↔ ∀ n < N, Nat.gcd n N = 1 → P n := by
  constructor
  · intro h n hn hc
    have := h (ZMod.unitOfCoprime n hc)
    rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hn] at this
  · intro h u
    exact h _ (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u)

private theorem exists_mem_mask_iff {m : ℕ} (hv : validB N m = true) (P : ℕ → Prop) :
    (∃ d ∈ maskSub m hv, P (d : ZMod N).val) ↔ ∃ e < N, m.testBit e = true ∧ P e := by
  constructor
  · rintro ⟨d, hd, hP⟩
    exact ⟨_, ZMod.val_lt _, mem_maskSub.mp hd, hP⟩
  · rintro ⟨e, he, hb, hP⟩
    have hc := validB_cop hv he hb
    refine ⟨ZMod.unitOfCoprime e hc, ?_, ?_⟩
    · rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt he]
      exact hb
    · rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt he]

theorem iotaStable_iff {m : ℕ} (hv : validB N m = true) (Q : ℕ) :
    (∀ u, u ∈ maskSub m hv ↔ ∃ d ∈ maskSub m hv, IsIota N Q d u) ↔ iotaB N m Q = true := by
  simp only [isIota_iff]
  have h1 : ∀ u : (ZMod N)ˣ, ((∃ d ∈ maskSub m hv, (u : ZMod N).val * (d : ZMod N).val % Q = 1 % Q ∧
      (u : ZMod N).val % (N / Q) = (d : ZMod N).val % (N / Q)) ↔
      ∃ e < N, m.testBit e = true ∧ ((u : ZMod N).val * e % Q = 1 % Q ∧
        (u : ZMod N).val % (N / Q) = e % (N / Q))) := fun u =>
    exists_mem_mask_iff hv (fun e => (u : ZMod N).val * e % Q = 1 % Q ∧
      (u : ZMod N).val % (N / Q) = e % (N / Q))
  simp only [h1]
  simp only [mem_maskSub]
  rw [forall_units_iff' (fun n => (m.testBit n = true ↔ ∃ e < N, m.testBit e = true ∧
      (n * e % Q = 1 % Q ∧ n % (N / Q) = e % (N / Q))))]
  unfold iotaB
  rw [List.all_eq_true]
  refine forall_congr' fun n => ?_
  rw [List.mem_range]
  refine imp_congr_right fun _ => ?_
  have hany : ((List.range N).any fun e => m.testBit e && n * e % Q == 1 % Q &&
      n % (N / Q) == e % (N / Q)) = true ↔ ∃ e < N, m.testBit e = true ∧
        (n * e % Q = 1 % Q ∧ n % (N / Q) = e % (N / Q)) := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have hR : (!(Nat.gcd n N == 1) || (m.testBit n == (List.range N).any fun e =>
      m.testBit e && n * e % Q == 1 % Q && n % (N / Q) == e % (N / Q))) = true ↔
      (Nat.gcd n N ≠ 1 ∨ (m.testBit n = true ↔ ∃ e < N, m.testBit e = true ∧
        (n * e % Q = 1 % Q ∧ n % (N / Q) = e % (N / Q)))) := by
    rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, Bool.eq_iff_iff, hany]
  rw [hR]
  by_cases hc : Nat.gcd n N = 1
  · simp only [hc, ne_eq, not_true_eq_false, false_or, forall_const]
  · simp only [hc, ne_eq, not_false_eq_true, true_or, IsEmpty.forall_iff]

theorem sIota_eq_sIotaB {m : ℕ} (hv : validB N m = true) : sIota N (maskSub m hv) = sIotaB N m := by
  set L := (List.range (N + 1)).filter fun Q =>
    decide (0 < Q) && N % Q == 0 && Nat.gcd Q (N / Q) == 1 && iotaB N m Q
  have hnd : L.Nodup := (List.nodup_range).filter _
  have hmem : ∀ Q, Q ∈ L ↔ (Q ∣ N ∧ Nat.Coprime Q (N / Q) ∧
      ∀ u, u ∈ maskSub m hv ↔ ∃ d ∈ maskSub m hv, IsIota N Q d u) := by
    intro Q
    rw [iotaStable_iff hv]
    simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Nat.Coprime]
    have hN := Nat.pos_of_ne_zero (NeZero.ne N)
    constructor
    · rintro ⟨-, ⟨⟨hQ, hd⟩, hc⟩, hi⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hd, hc, hi⟩
    · rintro ⟨hd, hc, hi⟩
      have hQ : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hd), ⟨⟨hQ, Nat.mod_eq_zero_of_dvd hd⟩, hc⟩, hi⟩
  have hcard : Nat.card {Q // Q ∈ L} = L.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun Q => List.mem_toFinset.symm)
  rw [sIota, sIotaB, ← hcard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun Q => (hmem Q).symm)

end Bridge

/-- The rows of Table 2 whose level is divisible by neither `4` nor `9`. -/
def sIotaRows : Finset (Fin 28) :=
  Finset.univ.filter fun i => ¬ 4 ∣ (entries i).level ∧ ¬ 9 ∣ (entries i).level

theorem card_sIotaRows : sIotaRows.card = 17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sIotaB_rows : ∀ i ∈ sIotaRows,
    (entries i).diamondIndex * sIotaB (entries i).level (rowMask (entries i)) = isColumn i := by
  decide +kernel

/-- **The column `i_Δ s_Δ` of Table 2** for the 17 rows with `4 ∤ N` and `9 ∤ N`. -/
theorem index_mul_sDelta (i : Fin 28) (hi : i ∈ sIotaRows) :
    (entries i).subgroup.index * sDelta (entries i).level (entries i).subgroup = isColumn i := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  have hi' := Finset.mem_filter.mp hi
  rw [sDelta_eq_sIota' _ hi'.2.1 hi'.2.2, ← maskSub_eq i, sIota_eq_sIotaB, maskSub_eq i,
    (NormalizerLean.Table2.indices i).1]
  exact sIotaB_rows i hi

end Paper60.RMTable2

#print axioms Paper60.RMTable2.index_mul_sDelta
