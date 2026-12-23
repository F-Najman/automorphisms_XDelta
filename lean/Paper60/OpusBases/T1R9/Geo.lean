import Paper60.OpusBases.T1R9.GeoData

/-! # The quintic del Pezzo surface through the canonical curve of `X_Δ(31)`

`QC k` are the six quadrics of `T1R9.GeoData` as complex matrices and `qf k x = xᵀ QC_k x` (twice
the quadric). `Ω(x) = Σᵢ xᵢ AZ i` is a skew matrix of linear forms, and the five quadrics of the
quintic del Pezzo surface are its `4 × 4` Pfaffians: `qf (j + 1) x = −2 Pf_j(Ω(x))` (`qf_pf`).
Consequently the rows of `Ω` are linear syzygies: `Σⱼ Ω(x)_{rj} qf (j + 1) x = 0` (`row_syz`),
from the identity `Σⱼ M_{rj} Pf_j(M) = 0` for skew `5 × 5` matrices (`skew_pf_syz`). -/

namespace Paper60.OpusBases.T1R9

open Matrix

/-- The complex quadrics (Hessians). -/
def QC (k : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ := (QZ k).map (Int.cast : ℤ → ℂ)

theorem QC_apply (k : Fin 6) (i j : Fin 6) : QC k i j = (QZ k i j : ℂ) := rfl

/-- `xᵀ QC_k x`, twice the `k`-th quadric. -/
def qf (k : Fin 6) (x : Fin 6 → ℂ) : ℂ := x ⬝ᵥ (QC k *ᵥ x)

/-- The skew matrices `AZ i` over `ℂ`. -/
def AC (i : Fin 6) : Matrix (Fin 5) (Fin 5) ℂ := (AZ i).map (Int.cast : ℤ → ℂ)

/-- `Ω(x) = Σᵢ xᵢ AZ i`. -/
def Om (x : Fin 6 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ := ∑ i, x i • AC i

theorem Om_apply (x : Fin 6 → ℂ) (a b : Fin 5) : Om x a b = ∑ i, x i * (AZ i a b : ℂ) := by
  simp [Om, AC, Matrix.sum_apply]

theorem Om_add (x y : Fin 6 → ℂ) : Om (x + y) = Om x + Om y := by
  simp [Om, add_smul, Finset.sum_add_distrib]

theorem Om_smul (c : ℂ) (x : Fin 6 → ℂ) : Om (c • x) = c • Om x := by
  simp [Om, Finset.smul_sum, smul_smul]

theorem Om_single (i : Fin 6) : Om (Pi.single i 1) = AC i := by
  simp [Om, Pi.single_apply]

theorem AZ_skew : ∀ i a b, AZ i b a = -AZ i a b := by decide +kernel

theorem Om_skew (x : Fin 6 → ℂ) (a b : Fin 5) : Om x b a = -Om x a b := by
  simp only [Om_apply, AZ_skew _ a b, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

/-! ### Pfaffians -/

/-- The Pfaffian of the `4 × 4` principal submatrix on `a, b, c, d`. -/
def pf4 (M : Matrix (Fin 5) (Fin 5) ℂ) (a b c d : Fin 5) : ℂ :=
  M a b * M c d - M a c * M b d + M a d * M b c

/-- The signed `4 × 4` Pfaffians: `Pf_j` omits the index `j`. -/
def Pf (j : Fin 5) (M : Matrix (Fin 5) (Fin 5) ℂ) : ℂ :=
  ![pf4 M 1 2 3 4, -pf4 M 0 2 3 4, pf4 M 0 1 3 4, -pf4 M 0 1 2 4, pf4 M 0 1 2 3] j

set_option maxHeartbeats 1000000 in
/-- **The rows of a skew matrix annihilate its Pfaffian vector.** -/
theorem skew_pf_syz (M : Matrix (Fin 5) (Fin 5) ℂ) (hM : ∀ a b, M b a = -M a b) (r : Fin 5) :
    ∑ j, M r j * Pf j M = 0 := by
  have h0 (a : Fin 5) : M a a = 0 := by
    have := hM a a
    linear_combination this / 2
  simp only [Fin.sum_univ_five, Pf, pf4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, hM 1 0, hM 2 0, hM 3 0, hM 4 0,
      hM 2 1, hM 3 1, hM 4 1, hM 3 2, hM 4 2, hM 4 3, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxHeartbeats 4000000 in
/-- **The quadrics of the del Pezzo surface are the Pfaffians of `Ω`.** -/
theorem qf_pf (x : Fin 6 → ℂ) (j : Fin 5) : qf j.succ x = -2 * Pf j (Om x) := by
  simp only [qf, Pf, pf4, Om_apply, dotProduct, mulVec, Fin.sum_univ_six, Fin.sum_univ_five,
    QC_apply]
  fin_cases j <;> simp [QZ, AZ] <;> ring

/-- **The rows of `Ω` are syzygies.** -/
theorem row_syz (x : Fin 6 → ℂ) (r : Fin 5) : ∑ j : Fin 5, Om x r j * qf j.succ x = 0 := by
  simp only [qf_pf]
  have h := skew_pf_syz (Om x) (Om_skew x) r
  calc ∑ j : Fin 5, Om x r j * (-2 * Pf j (Om x)) = -2 * ∑ j, Om x r j * Pf j (Om x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-! ### Data checks -/

theorem QZ_symm : ∀ k, (QZ k)ᵀ = QZ k := by decide +kernel

theorem QC_symm (k : Fin 6) : (QC k)ᵀ = QC k := by
  rw [QC, ← transpose_map, QZ_symm]

/-- The pivot matrix and its inverse. -/
theorem W_inv : ∀ k m : Fin 6, ∑ l, QZ k (piv l).1 (piv l).2 * WiZ l m = if k = m then 1 else 0 := by
  decide +kernel

/-- Every monomial `xᵢxⱼ`, `i ≤ j`, is a pivot or one of the `pairs`. -/
theorem cover : ∀ i j : Fin 6, i ≤ j → (∃ l, piv l = (i, j)) ∨ ∃ a, pairs a = (i, j) := by
  decide +kernel

end Paper60.OpusBases.T1R9
