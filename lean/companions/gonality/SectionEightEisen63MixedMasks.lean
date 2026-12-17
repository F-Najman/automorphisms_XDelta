import Paper60.IndependentWork.GenusEnumeration.Result

/-! # The mixed product subgroups at level 63 and their Sturm bounds -/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level63C

theorem valid : validB 63 0x40840a0420502102 = true := by decide +kernel
theorem size : sizeB 63 0x40840a0420502102 = 12 := by decide +kernel
theorem sturm : psiB 63 * (Nat.totient 63 / sizeB 63 0x40840a0420502102) ≤ 6 * 48 := by
  rw [size]
  decide +kernel

#print axioms valid
#print axioms size
#print axioms sturm
end Level63C

namespace Level63D

theorem valid : validB 63 0x40a05020040a0502 = true := by decide +kernel
theorem size : sizeB 63 0x40a05020040a0502 = 12 := by decide +kernel
theorem sturm : psiB 63 * (Nat.totient 63 / sizeB 63 0x40a05020040a0502) ≤ 6 * 48 := by
  rw [size]
  decide +kernel

#print axioms valid
#print axioms size
#print axioms sturm
end Level63D

end Paper60.OggPort.Scan.Eisen
