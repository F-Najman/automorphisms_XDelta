import SectionEightEisenTrace
import SectionEightEisenCycle
import SectionEightEisen29H4
import SectionEightEisen29H14
import SectionEightEisen31H10
import SectionEightEisen37H18
import SectionEightEisen43H14

/-! # Signed permutation and Hecke certificates on intermediate curves -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level29H4
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private def f : Fin 42 → Fin 42 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40]
private def b : Fin 42 → Fin 42 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40]

theorem invariant (hv : validB 29 268570626 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 2) hv e (w i) 12 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 29 268570626 = true) :
    (16 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 35) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 20184 (by decide)
    1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots) 15 (by decide)
    A D heckeChecked diamondChecked 16 traceChecked

#print axioms lower
end Level29H4

namespace Level29H14
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private def f : Fin 49 → Fin 49 :=
  ![1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32, 33, 34, 28, 36, 37, 38, 39, 40, 41, 35, 43, 44, 45, 46, 47, 48, 42]
private def b : Fin 49 → Fin 49 :=
  ![6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30, 31, 32, 33, 41, 35, 36, 37, 38, 39, 40, 48, 42, 43, 44, 45, 46, 47]

theorem invariant (hv : validB 29 332473074 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 7) hv e (w i) 4 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 29 332473074 = true) :
    (16 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 10) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 3364 (by decide)
    1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots) 15 (by decide)
    A D heckeChecked diamondChecked 16 traceChecked

#print axioms lower
end Level29H14

namespace Level31H10
private instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private def f : Fin 55 → Fin 55 :=
  ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25, 31, 32, 33, 34, 30, 36, 37, 38, 39, 35, 41, 42, 43, 44, 40, 46, 47, 48, 49, 45, 51, 52, 53, 54, 50]
private def b : Fin 55 → Fin 55 :=
  ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28, 34, 30, 31, 32, 33, 39, 35, 36, 37, 38, 44, 40, 41, 42, 43, 49, 45, 46, 47, 48, 54, 50, 51, 52, 53]

theorem invariant (hv : validB 31 1753317654 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 5) hv e (w i) 2 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 31 1753317654 = true) :
    (15 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 16) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 3844 (by decide)
    1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots) 16 (by decide)
    A D heckeChecked diamondChecked 15 traceChecked

#print axioms lower
end Level31H10

namespace Level37H18
private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private def f : Fin 54 → Fin 54 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 37, 38, 39, 40, 41, 42, 43, 44, 36, 46, 47, 48, 49, 50, 51, 52, 53, 45]
private def b : Fin 54 → Fin 54 :=
  ![8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 44, 36, 37, 38, 39, 40, 41, 42, 43, 53, 45, 46, 47, 48, 49, 50, 51, 52]

theorem invariant (hv : validB 37 96068509338 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 9) hv e (w i) 3 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 37 96068509338 = true) :
    (8 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 13) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 21904 (by decide)
    1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots) 19 (by decide)
    A D heckeChecked diamondChecked 8 traceChecked

#print axioms lower
end Level37H18

namespace Level43H14
private instance : Fact (Nat.Prime 43) := ⟨by decide⟩

private def f : Fin 91 → Fin 91 :=
  ![1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32, 33, 34, 28, 36, 37, 38, 39, 40, 41, 35, 43, 44, 45, 46, 47, 48, 42, 50, 51, 52, 53, 54, 55, 49, 57, 58, 59, 60, 61, 62, 56, 64, 65, 66, 67, 68, 69, 63, 71, 72, 73, 74, 75, 76, 70, 78, 79, 80, 81, 82, 83, 77, 85, 86, 87, 88, 89, 90, 84]
private def b : Fin 91 → Fin 91 :=
  ![6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30, 31, 32, 33, 41, 35, 36, 37, 38, 39, 40, 48, 42, 43, 44, 45, 46, 47, 55, 49, 50, 51, 52, 53, 54, 62, 56, 57, 58, 59, 60, 61, 69, 63, 64, 65, 66, 67, 68, 76, 70, 71, 72, 73, 74, 75, 83, 77, 78, 79, 80, 81, 82, 90, 84, 85, 86, 87, 88, 89]

theorem invariant (hv : validB 43 7185620863254 = true) :
    ∀ i, Invariant (maskSub _ hv) e (w i) := by
  have hw : ∀ i j, w i (f j) = w i j := by decide +kernel
  exact fun i => invariant_cycle (r := 7) hv e (w i) 2 f b (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hw i)

theorem lower (hv : validB 43 7185620863254 = true) :
    (20 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  exact certificate (bound := 22) hv (by decide) (by decide +kernel)
    e w (fun i => quad_cusp (boundary i)) (invariant hv) q expanded
    degrees (by decide +kernel) 7396 (by decide)
    1 (by simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] using pivots) 22 (by decide)
    A D heckeChecked diamondChecked 20 traceChecked

#print axioms lower
end Level43H14

end Paper60.OggPort.Scan.Eisen
