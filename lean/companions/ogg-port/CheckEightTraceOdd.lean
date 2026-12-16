import Paper60.SectionSeven.ExtraSource69T2
import Paper60.SectionSeven.ResidualSource75T2

/-! # The trace at 2 for levels 69 and 75

Use the original level-69 family directly. At 75 include all four eta
quotients and one Hecke translate to produce a five-dimensional family.
-/

namespace Paper60.SectionSeven.Residual

open CongruenceSubgroup TauCeti Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open scoped Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false


namespace Source69T2
open private action family coeff_family q A from Paper60.SectionSeven.ExtraSource69T2

theorem strictTrace69 : HasStrictTrace 69 := by
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 1 → Fin 4 → Fin 4 → ℤ :=
    ![![![-4, 1, 2, 1], ![-1, 1, 0, 0], ![2, -1, -1, 0], ![1, -1, -1, 0]]]
  exact strictTrace_of_degeneracy (M := 69) (p := 2) (B := 32)
    (by decide) (by decide) family q coeff_family A action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace69
end Source69T2

namespace Source75T2
open private etaData etaQ etaCoeff sturm from Paper60.SectionSeven.ResidualSource75T2

private def words75 : Fin 5 → List ℕ := ![[], [], [], [], [2]]
private def pick : Fin 5 → Fin 4 := ![0, 1, 2, 3, 1]

private noncomputable def family75 (i : Fin 5) : SH (Gamma0 75) :=
  heckeWord (words75 i) (etaForm (etaData (pick i)))

private def row75 (i : Fin 5) : ℕ → ℤ :=
  heckeWordCoefficient (words75 i) (etaQ (pick i))

private theorem coeff75 (i : Fin 5) (n : ℕ) (hn : n ≤ 58) :
    coeffLin 75 n (family75 i) = (row75 i n : ℂ) := by
  have good : ∀ j : Fin 5, (words75 j).all (fun l ↦ decide (l.Prime ∧ l.Coprime 75)) =
    true := by decide +kernel
  have hw : ∀ j : Fin 5, (words75 j).prod ≤ 2 := by decide
  exact coeff_heckeWord (words75 i) (etaForm (etaData (pick i))) (etaQ (pick i)) (etaCoeff (pick i))
    (fun l hl ↦ of_decide_eq_true (List.all_eq_true.mp (good i) l hl)) n
    ((Nat.mul_le_mul hn (hw i)).trans (by decide))

private def matrix75 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-1,0,5,0,5], ![0,0,2,0,4], ![0,0,2,0,2], ![0,0,1,-1,1], ![0,1,-1,0,-1]]

private theorem action75 :
    ∀ i, heckeGamma0 75 2 (family75 i) = ∑ j : Fin 5, (matrix75 j i : ℂ) • family75 j :=
  hecke_eq_of_jet sturm (by decide) (by decide) family75 row75
    (fun i n h ↦ coeff75 i n (by omega)) matrix75 (by decide +kernel)

theorem strictTrace75 : HasStrictTrace 75 := by
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1,2,3,4,5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-2,1,-3,1,1], ![0,1,-1,0,0], ![-1,0,-2,1,0], ![0,0,-1,0,0], ![1,0,1,0,0]]]
  exact strictTrace_of_degeneracy (M := 75) (p := 2) (B := 58)
    (by decide) (by decide) family75 row75 coeff75 matrix75 action75
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace75
end Source75T2
end Paper60.SectionSeven.Residual
