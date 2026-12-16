import CheckEightInertBase
import Paper60.SectionSeven.ResidualSource11T2
import Paper60.SectionSeven.ResidualSource23T5
import Paper60.SectionSeven.ResidualSource47T5
import Paper60.SectionSeven.ResidualSource59T2
import Paper60.SectionSeven.ResidualSource62T3
import Paper60.SectionSeven.ResidualSource83T2
import Paper60.SectionSeven.ResidualSource87T5
import Paper60.SectionSeven.ExtraSource134T3
import Paper60.SectionSeven.ResidualSource158T3

/-! # Reuse §7 eta-quotient families at smaller target levels

Only the degeneracy divisors and the independent coefficient columns
change. The Hecke identities are the original ones.
-/

namespace Paper60.SectionSeven.Residual

open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Source11T2
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource11T2

theorem strictTrace99 : StrictTraceDelta 99 2 := by
  intro _ _
  let ds : Fin 3 → ℕ := ![1, 3, 9]
  let degrees : Fin 3 → ℕ := ![1, 3, 9]
  let leftInverse : Fin 3 → Fin 1 → Fin 3 → ℤ :=
    ![![![1, 0, 0]], ![![1, 1, 0]], ![![3, 1, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 99) (M := 11) (p := 2) (B := 116)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace99

end Source11T2

namespace Source23T5
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource23T5

theorem strictTrace138 : StrictTraceDelta 138 5 := by
  intro _ _
  let ds : Fin 4 → ℕ := ![1, 2, 3, 6]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 9, 12]
  let leftInverse : Fin 4 → Fin 2 → Fin 8 → ℤ :=
    ![![![4, 0, 0, 0, 2, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0]], ![![4, 4, 0, 4, 0, 0, 0, 0], ![0, 2, 0, 0, -1, 0, 0, 0]], ![![6, 0, 2, 0, 2, 0, -2, 0], ![2, 0, 2, 0, 2, 0, 0, 0]], ![![4, 12, 4, 4, -4, 4, 0, 4], ![7, 2, 1, 4, 1, 2, 1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 138) (M := 23) (p := 5) (B := 23)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace138

end Source23T5

namespace Source47T5
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource47T5

theorem strictTrace94 : StrictTraceDelta 94 5 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8]
  let leftInverse : Fin 2 → Fin 4 → Fin 8 → ℤ :=
    ![![![-4, 0, 0, 0, 1, 0, 2, 0], ![2, 0, 0, 0, -2, 0, -2, 0], ![3, 0, 1, 0, -1, 0, -1, 0], ![2, 0, 0, 0, 0, 0, 0, 0]], ![![7, -4, -3, 0, -1, 2, -1, 2], ![3, 0, 1, 4, -2, 2, -3, 0], ![2, 2, 0, 2, 0, 2, 0, 0], ![-1, 2, 1, 0, 1, 0, 1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 94) (M := 47) (p := 5) (B := 40)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem strictTrace141 : StrictTraceDelta 141 5 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 3]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 9, 12]
  let leftInverse : Fin 2 → Fin 4 → Fin 8 → ℤ :=
    ![![![-6, -4, 0, 2, -1, 0, 0, 0], ![2, 4, 0, -2, -1, 0, 0, 0], ![6, 0, 0, -2, -1, 0, 0, 0], ![4, 0, 0, 0, 0, 0, 0, 0]], ![![12, -4, -8, -4, -2, 0, 4, 4], ![10, 4, 0, 6, 3, 8, 4, 0], ![4, 4, 4, 4, 4, 4, 4, 0], ![-2, 4, 4, 2, 1, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 141) (M := 47) (p := 5) (B := 40)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace94
#print axioms strictTrace141

end Source47T5

namespace Source59T2
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource59T2

theorem strictTrace59 : StrictTraceDelta 59 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-2, 0, -2, -4, 2], ![2, 0, 0, 1, 0], ![2, 0, 2, 2, 0], ![0, 1, 2, 2, 0], ![2, 0, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 59) (M := 59) (p := 2) (B := 23)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem strictTrace177 : StrictTraceDelta 177 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-2, 0, -2, -4, 2], ![2, 0, 0, 1, 0], ![2, 0, 2, 2, 0], ![0, 1, 2, 2, 0], ![2, 0, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 177) (M := 59) (p := 2) (B := 23)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace59
#print axioms strictTrace177

end Source59T2

namespace Source62T3
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource62T3

theorem strictTrace62 : StrictTraceDelta 62 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 1 → Fin 4 → Fin 4 → ℤ :=
    ![![![-2, 2, 2, 2], ![-2, 0, 1, 0], ![-3, 1, 1, 0], ![-1, 1, 1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 62) (M := 62) (p := 3) (B := 48)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem strictTrace124 : StrictTraceDelta 124 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 1 → Fin 4 → Fin 4 → ℤ :=
    ![![![-2, 2, 2, 2], ![-2, 0, 1, 0], ![-3, 1, 1, 0], ![-1, 1, 1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 124) (M := 62) (p := 3) (B := 48)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace62
#print axioms strictTrace124

end Source62T3

namespace Source83T2
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource83T2

theorem strictTrace83 : StrictTraceDelta 83 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 7]
  let leftInverse : Fin 1 → Fin 6 → Fin 6 → ℤ :=
    ![![![-18, 8, 6, 0, 0, 2], ![6, -1, -2, -1, 0, 0], ![6, -2, -2, 0, 0, 0], ![2, -1, 0, 1, 1, 0], ![2, 0, 0, 1, 1, 0], ![2, 0, 0, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 83) (M := 83) (p := 2) (B := 28)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace83

end Source83T2

namespace Source87T5
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource87T5

theorem strictTrace174 : StrictTraceDelta 174 5 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let leftInverse : Fin 2 → Fin 5 → Fin 10 → ℤ :=
    ![![![-7, 0, -6, 0, 1, 0, 5, 0, 8, 0], ![-2, 0, 0, 0, 2, 0, 2, 0, 0, 0], ![2, 0, 2, 0, 0, 0, -2, 0, -2, 0], ![5, 0, 0, 0, -1, 0, -3, 0, -2, 0], ![1, 0, 0, 0, -1, 0, -3, 0, -2, 0]], ![![19, -8, -1, -5, -2, -3, -5, 11, -3, 4], ![-10, 4, -2, -2, 0, -2, 6, -2, 2, 0], ![2, 0, 0, 2, -2, 2, -2, -2, 0, 0], ![-1, 0, 1, 3, 0, 1, -1, -1, -1, 0], ![7, -4, -1, 3, -2, 1, -5, -1, -3, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 174) (M := 87) (p := 5) (B := 100)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace174

end Source87T5

namespace Source134T3
open private action family coeff_family q A from Paper60.SectionSeven.ExtraSource134T3

theorem strictTrace134 : StrictTraceDelta 134 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![14, -18, 4, -12, -9], ![-3, 7, -2, 5, 3], ![-3, 4, -1, 3, 2], ![-2, 2, 0, 1, 1], ![-3, 5, -1, 3, 2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 134) (M := 134) (p := 3) (B := 102)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace134

end Source134T3

namespace Source158T3
open private action family coeff_family q A from Paper60.SectionSeven.ResidualSource158T3

theorem strictTrace158 : StrictTraceDelta 158 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 7 → ℕ := ![1, 2, 3, 4, 5, 7, 10]
  let leftInverse : Fin 1 → Fin 7 → Fin 7 → ℤ :=
    ![![![0, 0, 0, 6, 6, 0, 6], ![-4, 2, 1, -4, 0, 1, 0], ![-4, 2, 4, -4, 0, 4, 0], ![-5, 4, -1, -5, -3, 2, 0], ![1, 1, -1, -2, -3, -1, 0], ![-2, -2, 2, -2, 0, 2, 0], ![2, -1, 1, -1, 0, 1, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 158) (M := 158) (p := 3) (B := 120)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide)
    (by simpa using action)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace158

end Source158T3

end Paper60.SectionSeven.Residual
