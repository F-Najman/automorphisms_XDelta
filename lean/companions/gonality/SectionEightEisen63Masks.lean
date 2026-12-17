import Paper60.IndependentWork.GenusEnumeration.Result

/-! # The two signed subgroups at level 63 and their Sturm bounds -/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level63A

theorem valid : validB 63 0x4490014002800922 = true := by decide +kernel
theorem size : sizeB 63 0x4490014002800922 = 12 := by decide +kernel
theorem sturm : psiB 63 * (Nat.totient 63 / sizeB 63 0x4490014002800922) ≤ 6 * 48 := by
  rw [size]
  decide +kernel

#print axioms valid
#print axioms size
#print axioms sturm
end Level63A

namespace Level63B

theorem valid : validB 63 0x6880800180010116 = true := by decide +kernel
theorem size : sizeB 63 0x6880800180010116 = 12 := by decide +kernel
theorem sturm : psiB 63 * (Nat.totient 63 / sizeB 63 0x6880800180010116) ≤ 6 * 48 := by
  rw [size]
  decide +kernel

#print axioms valid
#print axioms size
#print axioms sturm
end Level63B

end Paper60.OggPort.Scan.Eisen
