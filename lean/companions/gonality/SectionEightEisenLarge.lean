import SectionEightEisenTrace
import SectionEightEisenCycle
import SectionEightEisen61H30
import SectionEightEisen37H4
import SectionEightEisen43H6
import SectionEightEisen61H12
import SectionEightEisen61H20

/-! # Signed permutation and Hecke certificates on intermediate curves -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level61H30
private instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private def f : Fin 150 → Fin 150 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 15, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 30, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 75, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 90, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 105, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 120, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 135]
private def b : Fin 150 → Fin 150 :=
  ![14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 29, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 44, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 59, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 74, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 89, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 104, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 119, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 134, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 149, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148]

theorem invariant (hv : validB 61 1662926210933060154 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 15) hv e (w i) 4 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 61 1662926210933060154 = true) :
    (23 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 21) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 59536 (by decide)
    1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots) 31 (by decide)
    A D heckeChecked diamondChecked 23 traceChecked

#print axioms lower
end Level61H30

namespace Level37H4
private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private def f : Fin 64 → Fin 64 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62]
private def b : Fin 64 → Fin 64 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62]

theorem invariant (hv : validB 37 70866960450 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 2) hv e (w i) 6 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 37 70866960450 = true) :
    (32 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 57) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 65712 (by decide)
    W pivots 19 (by decide)
    A D heckeChecked diamondChecked 32 traceChecked

#print axioms lower
end Level37H4

namespace Level43H6
private instance : Fact (Nat.Prime 43) := ⟨by decide⟩

private def f : Fin 81 → Fin 81 :=
  ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51, 55, 56, 54, 58, 59, 57, 61, 62, 60, 64, 65, 63, 67, 68, 66, 70, 71, 69, 73, 74, 72, 76, 77, 75, 79, 80, 78]
private def b : Fin 81 → Fin 81 :=
  ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 53, 51, 52, 56, 54, 55, 59, 57, 58, 62, 60, 61, 65, 63, 64, 68, 66, 67, 71, 69, 70, 74, 72, 73, 77, 75, 76, 80, 78, 79]

theorem invariant (hv : validB 43 4604204941506 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 3) hv e (w i) 6 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 43 4604204941506 = true) :
    (26 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 52) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 133128 (by decide)
    W pivots 22 (by decide)
    A D heckeChecked diamondChecked 26 traceChecked

#print axioms lower
end Level43H6

namespace Level61H12
private instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private def f : Fin 144 → Fin 144 :=
  ![1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24, 31, 32, 33, 34, 35, 30, 37, 38, 39, 40, 41, 36, 43, 44, 45, 46, 47, 42, 49, 50, 51, 52, 53, 48, 55, 56, 57, 58, 59, 54, 61, 62, 63, 64, 65, 60, 67, 68, 69, 70, 71, 66, 73, 74, 75, 76, 77, 72, 79, 80, 81, 82, 83, 78, 85, 86, 87, 88, 89, 84, 91, 92, 93, 94, 95, 90, 97, 98, 99, 100, 101, 96, 103, 104, 105, 106, 107, 102, 109, 110, 111, 112, 113, 108, 115, 116, 117, 118, 119, 114, 121, 122, 123, 124, 125, 120, 127, 128, 129, 130, 131, 126, 133, 134, 135, 136, 137, 132, 139, 140, 141, 142, 143, 138]
private def b : Fin 144 → Fin 144 :=
  ![5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 35, 30, 31, 32, 33, 34, 41, 36, 37, 38, 39, 40, 47, 42, 43, 44, 45, 46, 53, 48, 49, 50, 51, 52, 59, 54, 55, 56, 57, 58, 65, 60, 61, 62, 63, 64, 71, 66, 67, 68, 69, 70, 77, 72, 73, 74, 75, 76, 83, 78, 79, 80, 81, 82, 89, 84, 85, 86, 87, 88, 95, 90, 91, 92, 93, 94, 101, 96, 97, 98, 99, 100, 107, 102, 103, 104, 105, 106, 113, 108, 109, 110, 111, 112, 119, 114, 115, 116, 117, 118, 125, 120, 121, 122, 123, 124, 131, 126, 127, 128, 129, 130, 137, 132, 133, 134, 135, 136, 143, 138, 139, 140, 141, 142]

theorem invariant (hv : validB 61 1154470721324345346 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 6) hv e (w i) 21 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 61 1154470721324345346 = true) :
    (33 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 52) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 29768 (by decide)
    W pivots 31 (by decide)
    A D heckeChecked diamondChecked 33 traceChecked

#print axioms lower
end Level61H12

namespace Level61H20
private instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private def f : Fin 160 → Fin 160 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 51, 52, 53, 54, 55, 56, 57, 58, 59, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 90, 101, 102, 103, 104, 105, 106, 107, 108, 109, 100, 111, 112, 113, 114, 115, 116, 117, 118, 119, 110, 121, 122, 123, 124, 125, 126, 127, 128, 129, 120, 131, 132, 133, 134, 135, 136, 137, 138, 139, 130, 141, 142, 143, 144, 145, 146, 147, 148, 149, 140, 151, 152, 153, 154, 155, 156, 157, 158, 159, 150]
private def b : Fin 160 → Fin 160 :=
  ![9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48, 59, 50, 51, 52, 53, 54, 55, 56, 57, 58, 69, 60, 61, 62, 63, 64, 65, 66, 67, 68, 79, 70, 71, 72, 73, 74, 75, 76, 77, 78, 89, 80, 81, 82, 83, 84, 85, 86, 87, 88, 99, 90, 91, 92, 93, 94, 95, 96, 97, 98, 109, 100, 101, 102, 103, 104, 105, 106, 107, 108, 119, 110, 111, 112, 113, 114, 115, 116, 117, 118, 129, 120, 121, 122, 123, 124, 125, 126, 127, 128, 139, 130, 131, 132, 133, 134, 135, 136, 137, 138, 149, 140, 141, 142, 143, 144, 145, 146, 147, 148, 159, 150, 151, 152, 153, 154, 155, 156, 157, 158]

theorem invariant (hv : validB 61 1455791217086302986 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 10) hv e (w i) 8 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 61 1455791217086302986 = true) :
    (23 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 31) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 29768 (by decide)
    W pivots 31 (by decide)
    A D heckeChecked diamondChecked 23 traceChecked

#print axioms lower
end Level61H20

end Paper60.OggPort.Scan.Eisen
