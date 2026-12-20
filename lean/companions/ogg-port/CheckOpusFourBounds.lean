import Paper60.OpusBases.T1Row12Cusp
import Paper60.OpusBases.T2Row17Inf
import Paper60.OpusBases.T2Row18Inf
import Paper60.OpusBases.T2Row19Inf
import Paper60.OpusBases.T2Row20Inf
import Paper60.OpusBases.T2Row23Cusp
import Paper60.OpusBases.T2Row25Cusp
import Paper60.OpusBases.T2Row27Cusp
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

/-- Every row of Table 1 has a proved full order, so each list is a singleton. -/
def table1Bounds (i : Fin 42) : List ℕ := [OggPort.TableOne.fullOrder i]

theorem table1_singleton_count :
    (Finset.univ.filter (fun i ↦ (table1Bounds i).length = 1)).card = 42 := by
  decide +kernel

/-- The order on the Fourier field belongs to the displayed list for every row. -/
theorem table1_geometric_bounds (i : Fin 42) :
    let r := NormalizerLean.Table1.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    Nat.card (K ≃ₐ[Qb] K) ∈ table1Bounds i := by
  have hi : i ∈ OggPort.TableOne.provedRows := by
    revert i
    decide +kernel
  rw [table1Bounds, List.mem_singleton]
  exact (OggPort.TableOne.geometric_orders IsAlgClosed.lift i hi).1

#print axioms table1_singleton_count
#print axioms table1_geometric_bounds

def table2Bounds (i : Fin 28) : List ℕ :=
  if i ∈ OpusBases.table2ProvedRows then [(NormalizerLean.Table2.entries i).normalizerIndex]
  else match i.val with
    | 9 => [100, 200, 300, 600]
    | 10 => [500, 1000, 1500, 3000]
    | 13 => [240, 480, 720, 1440]
    | 14 => [480, 960, 1440, 2880]
    | 17 => [120, 240, 480, 840]
    | 18 => [360, 720, 1440, 2520]
    | 19 => [240, 480, 960, 1680]
    | 20 => [720, 1440, 2880, 5040]
    | 23 => [240, 480, 720, 960, 1440]
    | 25 => [240, 480, 720, 960, 1440]
    | 27 => [480, 960, 1440, 1920, 2880]
    | _ => []

theorem table2_singleton_count :
    (Finset.univ.filter (fun i ↦ (table2Bounds i).length = 1)).card = 17 := by
  decide +kernel

/-- The order on the Fourier field belongs to the displayed list for every row. -/
theorem table2_geometric_bounds (i : Fin 28) :
    let r := NormalizerLean.Table2.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    Nat.card (K ≃ₐ[Qb] K) ∈ table2Bounds i := by
  by_cases hi : i ∈ OpusBases.table2ProvedRows
  · have hc := (table2_geometric_orders IsAlgClosed.lift i hi).1
    rw [table2Bounds, ite_eq_left hi, List.mem_singleton]
    exact hc
  have rest : i ∈ ({9, 10, 13, 14, 17, 18, 19, 20, 23, 25, 27} : Finset (Fin 28)) := by
    revert i
    decide +kernel
  simp only [Finset.mem_insert, Finset.mem_singleton] at rest
  rcases rest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact transfer Table2Row9.genus_H (by decide) table2_row9_candidates
  · exact transfer Table2Mask.T2Row10.genus_H (by decide) Table2Mask.T2Row10.candidates
  · exact transfer Table2Row13.genus_H (by decide) table2_row13_candidates
  · exact transfer Table2Row14.genus_H (by decide) table2_row14_candidates
  · exact transfer Table2Row17.genus_H (by decide) OpusBases.T2Row17Inf.candidates'
  · exact transfer Table2Row18.genus_H (by decide) OpusBases.T2Row18Inf.candidates'
  · exact transfer Table2Row19.genus_H (by decide) OpusBases.T2Row19Inf.candidates'
  · exact transfer Table2Row20.genus_H (by decide) OpusBases.T2Row20Inf.candidates'
  · exact transfer Table2Mask.T2Row23.genus_H (by decide) OpusBases.T2Row23Cusp.candidates'
  · exact transfer Table2Mask.T2Row25.genus_H (by decide) OpusBases.T2Row25Cusp.candidates'
  · exact transfer Table2Mask.T2Row27.genus_H (by decide) OpusBases.T2Row27Cusp.candidates'

#print axioms table2_singleton_count
#print axioms table2_geometric_bounds

end Paper60.OpusFour
