import SectionEightEisen63Cusp
import SectionEightEisen63CBoundary
import SectionEightEisen63DBoundary

/-! # Cuspidality of all thirty mixed level-63 expressions -/

set_option autoImplicit false

namespace Paper60.OggPort.Scan.Eisen

namespace Level63C

theorem boundary (i : Fin 13) : MixedCusp.Boundary e (w i) :=
  ⟨rows, paired, pairedWeights i, atInfinity i, atZero i⟩

theorem cuspidal (i : Fin 13) : quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ :=
  MixedCusp.quad_cusp (boundary i)

#print axioms boundary
#print axioms cuspidal

end Level63C

namespace Level63D

theorem boundary (i : Fin 17) : MixedCusp.Boundary e (w i) :=
  ⟨rows, paired, pairedWeights i, atInfinity i, atZero i⟩

theorem cuspidal (i : Fin 17) : quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ :=
  MixedCusp.quad_cusp (boundary i)

#print axioms boundary
#print axioms cuspidal

end Level63D

end Paper60.OggPort.Scan.Eisen
