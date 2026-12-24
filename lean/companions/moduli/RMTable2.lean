import RMTable2Main
import RMTable2Count
import RMTable2Sdelta
import RMTable2SdeltaB
import RMTable2SdeltaC
import RMLemma103
import RMTable2HDelta

/-! # Table 2 of Paper 60: single import sink (worker r1)

* `Paper60.RMTable2.table2` — all 28 rows, on the arithmetic Fourier field: exact genus,
  not exceptional, `i_Δ`, the column `i_Δ s_Δ`, `#Aut(X_Δ(N)_Q̄) =` last column, all automorphisms
  modular, `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`.
* `Paper60.RMTable2.table2_marked` — the same order and modularity on every marked rational curve.
* `Paper60.RMTable2.isTable2Curve_iff`, `card_table2Curves` — Table 2 is exactly the list of
  curves with `N ≤ 200`, `g_Δ ≥ 2`, `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`; there are 28 of them.
* `Paper60.RMTable2.hDeltaCount_sum` — exactly 58 of the curves with `13 ≤ N ≤ 200`, `g_Δ ≥ 2`
  have `h_Δ ≠ h(N)`.
* `Paper60.RMLemma103.lemma_10_3` — Lemma 10.3.

Rows are indexed by `NormalizerLean.Table2.entries` (Lean order). `printedIndex` gives the
position in the printed table: Lean rows 18, 19 are printed rows 19, 18 (175: 6 and 175: 11), and
Lean rows 23, 24 are printed rows 24, 23 (200: 9 and 200: 9, 11).
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.OggPort NormalizerLean
open NormalizerLean.Table2

local notation "Qb" => AlgebraicClosure ℚ

theorem rows_cover (i : Fin 28) : i ∈ sIotaRows ∨ i ∈ allBRows ∨ i ∈ alRows := by
  fin_cases i <;> decide

/-- The column `i_Δ s_Δ` for all 28 rows. -/
theorem index_mul_sDelta_all (i : Fin 28) :
    (entries i).subgroup.index * sDelta (entries i).level (entries i).subgroup = isColumn i := by
  rcases rows_cover i with h | h | h
  · exact index_mul_sDelta i h
  · exact (index_mul_sDelta_allB i h).2
  · exact index_mul_sDelta_al i h

/-- **Table 2** (`table:order`, main.tex fd7834f lines 839–860), all 28 rows, on the arithmetic
Fourier field `F_Δ` of `X_Δ(N)` over `Q̄`. -/
theorem table2 (ι : Qb →ₐ[ℚ] ℂ) (i : Fin 28) :
    let r := entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let L := xHFunctionFieldBar r.level r.subgroup
    (-1 : (ZMod r.level)ˣ) ∈ r.subgroup ∧
    genusFF Qb L = genusColumn i ∧ 2 ≤ genusFF Qb L ∧
    (r.level ≠ 37 ∧ r.level ≠ 63 ∧ r.level ≠ 108) ∧
    ¬ IsExceptionalLevel r.level r.subgroup ∧
    r.subgroup.index = r.diamondIndex ∧
    r.subgroup.index * sDelta r.level r.subgroup = isColumn i ∧
    Nat.card (BG (GammaDeltaR r.level r.subgroup)) = r.normalizerIndex ∧
    Nat.card (L ≃ₐ[Qb] L) = r.normalizerIndex ∧
    (∀ a : L ≃ₐ[Qb] L, IsFourierModular r.level r.subgroup ι a) ∧
    ¬ NormG (GammaDeltaR r.level r.subgroup) ≤ Norm0 r.level := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := table2_fourier ι i
  exact ⟨h1, h2, h3, h4, h5, h6, index_mul_sDelta_all i, h7, h8, h9, h10⟩

end Paper60.RMTable2

#print axioms Paper60.RMTable2.table2
#print axioms Paper60.RMTable2.table2_marked
#print axioms Paper60.RMTable2.isTable2Curve_iff
#print axioms Paper60.RMTable2.card_table2Curves
#print axioms Paper60.RMTable2.index_mul_sDelta_all
#print axioms Paper60.RMLemma103.lemma_10_3
#print axioms Paper60.RMTable2.hDeltaCount_sum
