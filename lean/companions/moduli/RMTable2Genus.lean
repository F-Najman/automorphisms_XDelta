import Paper60.IndependentWork.GenusEnumeration.Result
import NormalizerDelta.Table2

/-! # Table 2: the residue masks of the 28 rows and their genera

For each row of `NormalizerLean.Table2.entries` we compute the residue mask of the subgroup
`⟨-1, a, b⟩` and identify `maskSub` of it with the row subgroup (generators lie in the mask and
the orders agree, the order coming from the certified diamond index). The genus formula on masks
(`GenusEnumeration.twelve_mul_genus_maskSub`) then gives the exact genus printed in Table 2.

Manuscript `main.tex` (fd7834f), Table 2 (`table:order`), column `g_Δ`.
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open NormalizerLean NormalizerLean.Table2 Paper60.IndependentWork.GenusEnumeration

/-- The genus column of Table 2, in the order of `Table2.entries` (Lean index). The printed
table lists `175: 11` before `175: 6` and `200: 9, 11` before `200: 9`; in Lean order these are
indices `19, 18` and `24, 23`. -/
def genusColumn : Fin 28 → ℕ := ![
  3, 4, 9, 17, 10, 19, 13, 31, 26, 16, 76, 33, 65, 37, 73, 46, 50, 29, 85, 57, 169, 49, 109,
  85, 37, 85, 73, 169]

/-- The column `i_Δ s_Δ` of Table 2, in Lean order. -/
def isColumn : Fin 28 → ℕ := ![
  6, 8, 8, 16, 54, 12, 24, 16, 10, 4, 20, 12, 24, 16, 32, 108, 12, 8, 24, 16, 48, 36, 24,
  16, 32, 16, 64, 32]

/-- Position of each Lean row in the printed Table 2 (0-based, left column then right column). -/
def printedIndex : Fin 28 → ℕ := ![
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18, 20, 21, 22,
  24, 23, 25, 26, 27]

/-- The residue mask of `⟨-1, a, b⟩ ≤ (ℤ/N)ˣ`, enumerated with the given periods. -/
def genMask (N a b r s : ℕ) : ℕ :=
  ((List.range 2).flatMap fun i => (List.range r).flatMap fun j =>
      (List.range s).map fun k => (N - 1) ^ i * a ^ j * b ^ k % N).foldl setBit 0

def rowMask (r : Row) : ℕ :=
  genMask r.level r.generator₁ r.generator₂ r.period₁ r.period₂

/-- The genus given by the formula on a mask (`12 g = 12 + ψ i - 3 ε₂ - 4 ε₃ - 6 ε∞`). -/
def genusB (N m : ℕ) : ℕ :=
  (12 + psiB N * (Nat.totient N / sizeB N m) -
    (3 * (e2B N m * (Nat.totient N / sizeB N m)) + 4 * (e3B N m * (Nat.totient N / sizeB N m)) +
      6 * cuspB N m (sizeB N m))) / 12

/-- The finite check of a row with printed genus `g`. -/
def rowCheck (r : Row) (g : ℕ) : Bool :=
  validB r.level (rowMask r) && (rowMask r).testBit (r.generator₁ % r.level) &&
    (rowMask r).testBit (r.generator₂ % r.level) &&
    sizeB r.level (rowMask r) * r.diamondIndex == Nat.totient r.level &&
    12 * g + (3 * (e2B r.level (rowMask r) * (Nat.totient r.level / sizeB r.level (rowMask r))) +
      4 * (e3B r.level (rowMask r) * (Nat.totient r.level / sizeB r.level (rowMask r))) +
      6 * cuspB r.level (rowMask r) (sizeB r.level (rowMask r))) ==
      12 + psiB r.level * (Nat.totient r.level / sizeB r.level (rowMask r))

set_option maxHeartbeats 0 in
theorem rowCheck_all : ∀ i : Fin 28, rowCheck (entries i) (genusColumn i) = true := by
  decide +kernel

theorem mask_valid (i : Fin 28) : validB (entries i).level (rowMask (entries i)) = true := by
  have h := rowCheck_all i
  simp only [rowCheck, Bool.and_eq_true] at h
  exact h.1.1.1.1

private theorem unit_mem_mask {N : ℕ} [NeZero N] {m a : ℕ} (hv : validB N m = true)
    (ha : Nat.Coprime a N) (hm : m.testBit (a % N) = true) :
    ZMod.unitOfCoprime a ha ∈ maskSub m hv := by
  rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  exact hm

/-- The mask subgroup is the subgroup of the row. -/
theorem maskSub_eq (i : Fin 28) :
    letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
    maskSub (rowMask (entries i)) (mask_valid i) = (entries i).subgroup := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  set r := entries i with hr
  have h := rowCheck_all i
  rw [← hr] at h
  simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hv, h1⟩, h2⟩, hsize⟩, -⟩ := h
  have hle : r.subgroup ≤ maskSub (rowMask r) (mask_valid i) := by
    refine sup_le (sup_le ?_ ?_) ?_ <;> rw [Subgroup.zpowers_le]
    · exact neg_one_mem_maskSub _
    · exact unit_mem_mask _ r.coprime₁ h1
    · exact unit_mem_mask _ r.coprime₂ h2
  have hidx := (NormalizerLean.Table2.indices i).1
  rw [← hr] at hidx
  have hcard := r.subgroup.card_mul_index
  rw [hidx, Nat.card_eq_fintype_card (α := (ZMod r.level)ˣ), ZMod.card_units_eq_totient] at hcard
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [card_maskSub]
  have hpos : 0 < r.diamondIndex := by
    rcases Nat.eq_zero_or_pos r.diamondIndex with h0 | h0
    · rw [h0, mul_zero] at hcard
      exact absurd hcard.symm (Nat.totient_pos.mpr (Nat.pos_of_ne_zero r.level_ne_zero)).ne'
    · exact h0
  exact (Nat.le_of_eq (Nat.eq_of_mul_eq_mul_right hpos (hsize.trans hcard.symm)))

/-- **The genus column of Table 2.** -/
theorem genus_eq (i : Fin 28) :
    letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
    Analytic.genus (gammaDelta (entries i).level (entries i).subgroup) = genusColumn i := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  have H := twelve_mul_genus_maskSub (rowMask (entries i)) (mask_valid i)
  rw [maskSub_eq i] at H
  have h := rowCheck_all i
  simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at h
  have h5 := h.2
  omega

theorem neg_one_mem (i : Fin 28) : (-1 : (ZMod (entries i).level)ˣ) ∈ (entries i).subgroup :=
  Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))

theorem two_le_genusColumn (i : Fin 28) : 2 ≤ genusColumn i := by
  fin_cases i <;> decide

end Paper60.RMTable2

#print axioms Paper60.RMTable2.maskSub_eq
#print axioms Paper60.RMTable2.genus_eq
