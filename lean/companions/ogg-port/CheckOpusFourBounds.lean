import Paper60.NearHurwitzWork.RefineHurwitz
import CheckOpusFourOrders
import CheckTableOneGeometric
import Paper60.OpusFour.Table1Tgap

/-! Certified lists of possible geometric orders on the two published tables.
The exact results in the companion take priority over coarser analytic bounds.
All indices are zero-based. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Paper60.OpusFour
open ModularCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

private theorem transfer {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} {g : ℕ}
    (hg : Analytic.genus (gammaDelta N Δ) = g) (h2 : 2 ≤ g) {l : List ℕ}
    (hc : Nat.card (Analytic.Aut (gammaDelta N Δ)) ∈ l) :
    let K := xHFunctionFieldBar N Δ
    Nat.card (K ≃ₐ[Qb] K) ∈ l := by
  dsimp only
  rw [card_fourierAut_eq_analytic N Δ (h2.trans hg.ge)]
  exact hc

def table1Bounds (i : Fin 42) : List ℕ :=
  if i ∈ OggPort.TableOne.provedRows then [OggPort.TableOne.fullOrder i]
  else match i.val with
    | 3 => [10, 20, 30, 40, 60, 90, 120]
    | 4 => [8, 16, 24, 32, 40, 48, 56, 72, 120, 144]
    | 5 => [12, 24, 36, 48, 60, 72, 108, 120, 144, 252]
    | 6 => [36, 72, 108, 144]
    | 7 => [8, 16, 24, 32, 40, 48, 56, 72, 120, 144]
    | 9 => [10, 20, 30, 40, 50, 60, 80, 90, 100, 120, 150, 180, 200, 240, 420]
    | 12 => [36, 72, 108, 144, 180, 216, 288, 504]
    | 15 => [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 96, 112, 120, 144, 216, 240, 288, 504]
    | 18 => [16, 32, 48, 64, 80, 96, 128, 144, 160, 192, 240, 288, 320, 384, 672]
    | 19 => [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 112, 120, 168, 280, 336]
    | 27 => [108, 216, 324, 432]
    | 28 => [32, 64, 96, 128, 160, 192, 288, 320, 384, 672]
    | 29 => [16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 224, 240, 336, 560, 672]
    | 32 => [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 160, 168,
        192, 216, 224, 240, 288, 360, 432, 480, 576, 1008]
    | 37 => [128, 256, 384, 640, 768]
    | 38 => [64, 128, 192, 256, 320, 384, 512, 576, 640, 768, 960, 1152, 1280, 1536, 2688]
    | _ => []

theorem table1_singleton_count :
    (Finset.univ.filter (fun i ↦ (table1Bounds i).length = 1)).card = 26 := by
  decide +kernel

/-- The order on the Fourier field belongs to the displayed list for every row. -/
theorem table1_geometric_bounds (i : Fin 42) :
    let r := NormalizerLean.Table1.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    Nat.card (K ≃ₐ[Qb] K) ∈ table1Bounds i := by
  by_cases hi : i ∈ OggPort.TableOne.provedRows
  · have hc := (OggPort.TableOne.geometric_orders IsAlgClosed.lift i hi).1
    rw [table1Bounds, ite_eq_left hi, List.mem_singleton]
    exact hc
  have rest : i ∈ ({3, 4, 5, 6, 7, 9, 12, 15, 18, 19, 27, 28, 29, 32, 37, 38} : Finset (Fin 42)) := by
    revert i
    decide +kernel
  simp only [Finset.mem_insert, Finset.mem_singleton] at rest
  let : NeZero (NormalizerLean.Table1.entries i).level :=
    ⟨(NormalizerLean.Table1.entries i).level_ne_zero⟩
  rcases rest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact transfer Table1Genera.genus_row3 (by decide) Table1Mask.T1Row3.candidates
  · exact transfer Table1Genera.genus_row4 (by decide) TgapTable.row4
  · exact transfer Table1Genera.genus_row5 (by decide) Table1Mask.T1Row5.candidates
  · refine transfer Table1Genera.genus_row6 (by decide) ?_
    change _ ∈ ([36, 72, 108, 144] : List ℕ)
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using NearHurwitzWork.table1_row6_genus_card_aut_refined.2.2
  · exact transfer Table1Genera.genus_row7 (by decide) TgapTable.row7
  · exact transfer Table1Genera.genus_row9 (by decide) Table1Mask.T1Row9.candidates
  · exact transfer Table1Genera.genus_row12 (by decide) Table1Mask.T1Row12.candidates
  · exact transfer Table1Genera.genus_row15 (by decide) TgapTable.row15
  · exact transfer Table1Genera.genus_row18 (by decide) TgapTable.row18
  · exact transfer Table1Genera.genus_row19 (by decide) TgapTable.row19
  · refine transfer Table1Genera.genus_row27 (by decide) ?_
    change _ ∈ ([108, 216, 324, 432] : List ℕ)
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using NearHurwitzWork.table1_row27_genus_card_aut_refined.2.2
  · exact transfer Table1Genera.genus_row28 (by decide) TgapTable.row28
  · exact transfer Table1Genera.genus_row29 (by decide) TgapTable.row29
  · exact transfer Table1Genera.genus_row32 (by decide) TgapTable.row32
  · exact transfer Table1Genera.genus_row37 (by decide) Table1Tgap.Row37.candidates
  · exact transfer Table1Genera.genus_row38 (by decide) TgapTable.row38

#print axioms table1_singleton_count
#print axioms table1_geometric_bounds

def table2Bounds (i : Fin 28) : List ℕ :=
  if i ∈ FullLevel.TableTwo.provedRows ∪ table2Full then [(NormalizerLean.Table2.entries i).normalizerIndex]
  else match i.val with
    | 2 => [120, 240]
    | 7 => [240, 480, 720, 1200, 1440]
    | 9 => [100, 200, 300, 600]
    | 10 => [500, 1000, 1500, 3000]
    | 11 => [336, 672, 2688]
    | 12 => [672, 1344, 5376]
    | 13 => [240, 480, 720, 1440]
    | 14 => [480, 960, 1440, 2880]
    | 17 => [120, 240, 360, 480, 840]
    | 18 => [360, 720, 1080, 1440, 2520]
    | 19 => [240, 480, 720, 960, 1680]
    | 20 => [720, 1440, 2160, 2880, 5040]
    | 22 => [672, 1344, 2016]
    | 23 => [240, 480, 720, 960, 1440, 1680, 3360]
    | 24 => [480, 1440]
    | 25 => [240, 480, 720, 960, 1440, 1680, 3360]
    | 26 => [960, 2880]
    | 27 => [480, 960, 1440, 1920, 2880, 3360, 6720]
    | _ => []

theorem table2_singleton_count :
    (Finset.univ.filter (fun i ↦ (table2Bounds i).length = 1)).card = 10 := by
  decide +kernel

/-- The order on the Fourier field belongs to the displayed list for every row. -/
theorem table2_geometric_bounds (i : Fin 28) :
    let r := NormalizerLean.Table2.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    Nat.card (K ≃ₐ[Qb] K) ∈ table2Bounds i := by
  by_cases hi : i ∈ FullLevel.TableTwo.provedRows ∪ table2Full
  · have hc := (table2_geometric_orders IsAlgClosed.lift i hi).1
    rw [table2Bounds, ite_eq_left hi, List.mem_singleton]
    exact hc
  have rest : i ∈ ({2, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
    revert i
    decide +kernel
  simp only [Finset.mem_insert, Finset.mem_singleton] at rest
  rcases rest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact transfer Table2Row2.genus_H (by decide) table2_row2_candidates
  · exact transfer Table2Mask.T2Row7.genus_H (by decide) Table2Mask.T2Row7.candidates
  · exact transfer Table2Row9.genus_H (by decide) table2_row9_candidates
  · exact transfer Table2Mask.T2Row10.genus_H (by decide) Table2Mask.T2Row10.candidates
  · exact transfer Table2Mask.T2Row11.genus_H (by decide) Table2Mask.T2Row11.candidates
  · exact transfer Table2Mask.T2Row12.genus_H (by decide) Table2Mask.T2Row12.candidates
  · exact transfer Table2Row13.genus_H (by decide) table2_row13_candidates
  · exact transfer Table2Row14.genus_H (by decide) table2_row14_candidates
  · exact transfer Table2Row17.genus_H (by decide) table2_row17_candidates
  · exact transfer Table2Row18.genus_H (by decide) table2_row18_candidates
  · exact transfer Table2Row19.genus_H (by decide) table2_row19_candidates
  · exact transfer Table2Row20.genus_H (by decide) table2_row20_candidates
  · exact transfer Table2Mask.T2Row22.genus_H (by decide) Table2Mask.T2Row22.candidates
  · exact transfer Table2Mask.T2Row23.genus_H (by decide) Table2Mask.T2Row23.candidates
  · exact transfer Table2Row24.genus_H (by decide) table2_row24_candidates
  · exact transfer Table2Mask.T2Row25.genus_H (by decide) Table2Mask.T2Row25.candidates
  · exact transfer Table2Row26.genus_H (by decide) table2_row26_candidates
  · exact transfer Table2Mask.T2Row27.genus_H (by decide) Table2Mask.T2Row27.candidates

#print axioms table2_singleton_count
#print axioms table2_geometric_bounds

end Paper60.OpusFour
