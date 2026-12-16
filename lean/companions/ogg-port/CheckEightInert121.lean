import CheckEightInertBase
import Paper60.SectionSeven.ExtraSource121T3

/-! # The inert prime two at level 121

Use the four forms of `ExtraSource121T3`. Their matrix for T₂ gives
a trace of ten for its square, exceeding nine.
-/

namespace Paper60.SectionSeven.Residual.Source121T3

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open private family q coeff_family sturm from Paper60.SectionSeven.ExtraSource121T3
open scoped Matrix

set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

private def A₂ : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 3, 0, -2], ![1, 0, 0, 0], ![0, -1, 0, 2], ![0, 0, 1, 0]]

private theorem action₂ :
    ∀ i, heckeGamma0 121 2 (family i) = ∑ j : Fin 4, (A₂ j i : ℂ) • family j :=
  hecke_eq_of_jet sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A₂ (by decide +kernel)

theorem strictTrace121 : StrictTraceDelta 121 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 6]
  let leftInverse : Fin 1 → Fin 4 → Fin 4 → ℤ :=
    ![![![0, -1, 0, 1], ![-1, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 121) (M := 121) (p := 2) (B := 66)
    (by decide) (by decide) family q coeff_family A₂ (d := 1) (by decide)
    (by simpa using action₂)
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 1)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace121

end Paper60.SectionSeven.Residual.Source121T3
