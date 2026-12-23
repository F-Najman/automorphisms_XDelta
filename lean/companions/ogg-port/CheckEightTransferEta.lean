import Paper60.SectionSeven.ExtraSource159T5
import Paper60.SectionSeven.ExtraSource119T3
import CheckEightInertBase
import Paper60.SectionSeven.ResidualSource47T2
import Paper60.SectionSeven.ResidualSource23T3
import Paper60.SectionSeven.ResidualSource59T3
import Paper60.SectionSeven.ResidualSource33T7
import Paper60.SectionSeven.ResidualSource78T5
import Paper60.SectionSeven.ResidualSource11T2
import Paper60.SectionSeven.ResidualSource35T2

/-! # Reuse §7 eta-quotient families at smaller target levels

Only the degeneracy divisors and the independent coefficient columns
change. The Hecke identities are the original ones.
-/

namespace Paper60.SectionSeven.Residual

open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Source47T2
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource47T2

theorem strictTrace47 : StrictTraceDelta 47 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 1 → Fin 4 → Fin 4 → ℤ :=
    ![![![-2, 0, 1, 1], ![0, 2, 1, 0], ![1, 1, 1, 0], ![1, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 47) (M := 47) (p := 2) (B := 29)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace47

end Source47T2

namespace Source23T3
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource23T3

theorem strictTrace115 : StrictTraceDelta 115 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 5]
  let degrees : Fin 4 → ℕ := ![1, 2, 5, 10]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![1, 2, 0, 0], ![-1, 0, 0, 0]], ![![-4, 2, 1, 2], ![0, 2, -1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 115) (M := 23) (p := 3) (B := 38)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace115

end Source23T3

namespace Source59T3
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource59T3

theorem strictTrace118 : StrictTraceDelta 118 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-2, 0, -2, -4, 2], ![2, 0, 0, 1, 0], ![2, 0, 2, 2, 0], ![0, 1, 2, 2, 0], ![2, 0, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 118) (M := 59) (p := 3) (B := 30)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace118

end Source59T3

namespace Source33T7
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource33T7

theorem strictTrace132 : StrictTraceDelta 132 7 := by
  intro _ _
  let ds : Fin 3 → ℕ := ![1, 2, 4]
  let degrees : Fin 9 → ℕ := ![1, 2, 3, 4, 5, 6, 8, 10, 12]
  let leftInverse : Fin 3 → Fin 3 → Fin 9 → ℤ :=
    ![![![2, 0, 1, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0]], ![![1, 2, 2, 0, 1, 1, 0, -1, 0], ![-1, 1, 0, 0, 1, 0, 0, -1, 0], ![1, 1, 0, 0, 1, 0, 0, 0, 0]], ![![4, 3, 2, 3, -2, 2, 1, 1, 1], ![2, 1, 0, 2, -2, 0, 1, 1, 0], ![2, 1, 0, 1, 0, 0, 0, 1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 132) (M := 33) (p := 7) (B := 116)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace132

end Source33T7

namespace Source78T5
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource78T5

theorem strictTrace156 : StrictTraceDelta 156 5 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 6 → ℕ := ![1, 2, 4, 5, 6, 8]
  let leftInverse : Fin 2 → Fin 3 → Fin 6 → ℤ :=
    ![![![0, 2, 0, 0, -2, 0], ![-16, 0, 0, 6, 0, 0], ![6, 0, 0, -2, 0, 0]], ![![-304, -4, 4, 116, 10, -14], ![-120, -2, 0, 46, 4, -6], ![34, 1, 0, -13, -1, 2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 156) (M := 78) (p := 5) (B := 140)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace156

end Source78T5

namespace Source11T2
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource11T2

theorem strictTrace165 : StrictTraceDelta 165 2 := by
  intro _ _
  let ds : Fin 3 → ℕ := ![1, 3, 5]
  let degrees : Fin 3 → ℕ := ![1, 3, 5]
  let leftInverse : Fin 3 → Fin 1 → Fin 3 → ℤ :=
    ![![![1, 0, 0]], ![![1, 1, 0]], ![![-1, 0, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 165) (M := 11) (p := 2) (B := 116)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace165

end Source11T2

namespace Source35T2
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource35T2

theorem strictTrace175 : StrictTraceDelta 175 2 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 5]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 5, 10, 15]
  let leftInverse : Fin 2 → Fin 3 → Fin 6 → ℤ :=
    ![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0]], ![![0, 1, 1, 1, 0, 0], ![0, -1, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 175) (M := 35) (p := 2) (B := 116)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace175

end Source35T2


namespace Source119T3
open private action family coeff_family q A from Paper60.SectionSeven.ExtraSource119T3

theorem strictTrace119 : StrictTraceDelta 119 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]
  let leftInverse : Fin 1 → Fin 6 → Fin 6 → ℤ :=
    ![![![-3, -1, 3, 3, 3, 1], ![1, 0, 2, 1, 0, 0], ![1, 2, -1, -1, -1, 0], ![1, 1, -1, -1, -1, 0], ![1, 0, -1, -1, 0, 0], ![1, 0, 0, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 119) (M := 119) (p := 3) (B := 72)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace119

end Source119T3


namespace Source159T5
open private action family coeff_family q A from Paper60.SectionSeven.ExtraSource159T5

theorem strictTrace159 : HasStrictTrace 159 := by
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 9]
  let leftInverse : Fin 1 → Fin 8 → Fin 8 → ℤ :=
    ![![![-61, 19, -82, -124, -85, -5, -45, 86], ![-137, -197, -218, -36, -33, -179, -63, 0], ![-74, 16, 26, 54, 28, 32, 30, 0], ![-14, 10, -16, -20, -4, 20, 8, 0], ![-46, -4, -28, 8, 36, -8, 14, 0], ![17, 37, 44, 12, 11, 31, 21, 0], ![-65, -15, 24, 30, 49, 13, 31, 0], ![21, -15, 24, 30, 49, 13, 31, 0]]]
  exact strictTrace_of_degeneracy (M := 159) (p := 5) (B := 180)
    (by decide) (by decide) family q coeff_family A action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 86)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace159

end Source159T5

end Paper60.SectionSeven.Residual
