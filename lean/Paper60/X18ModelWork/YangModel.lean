import Paper60.X18ModelWork.BranchStabilizer

/-! The change from Yang's level-18 cubic to the sextic used in the paper. -/

namespace Paper60.X18ModelWork.YangModel

open BranchStabilizer (f18)

variable {K : Type*} [Field K]

/-- Yang's equation in the level-18 row of §4.2 of *Defining equations of modular curves*. -/
def YangRelation (x y : K) : Prop :=
  y ^ 3 + x * y ^ 2 + (2 * x ^ 2 - 2 * x) * y = x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2

def sexticX (x y : K) : K := -(y / x)

def sexticY (x y : K) : K :=
  let t := y / x
  2 * x - (t ^ 3 + t ^ 2 + 2 * t + 3)

/-- Completing the square after dividing Yang's equation by `x²` gives the Magma sextic. -/
theorem sextic_relation {x y : K} (hx : x ≠ 0) (hy : YangRelation x y) :
    sexticY x y ^ 2 = f18 (sexticX x y) := by
  let t := y / x
  have ht : t * x = y := div_mul_cancel₀ y hx
  have h : x ^ 2 - (t ^ 3 + t ^ 2 + 2 * t + 3) * x + 2 * t + 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [mul_zero]
    unfold YangRelation at hy
    rw [← ht] at hy
    linear_combination -hy
  change (2 * x - (t ^ 3 + t ^ 2 + 2 * t + 3)) ^ 2 = f18 (-t)
  unfold f18
  linear_combination 4 * h

/-- The change of coordinates recovers both of Yang's generators from the sextic pair. -/
theorem recover_Yang_coordinates [CharZero K] {x y : K} (hx : x ≠ 0) :
    x = (sexticY x y - (sexticX x y) ^ 3 + (sexticX x y) ^ 2 -
      2 * sexticX x y + 3) / 2 ∧ y = -(sexticX x y) * x := by
  constructor
  · unfold sexticY sexticX
    field_simp
    ring
  · rw [sexticX, neg_neg, div_mul_cancel₀ _ hx]

end Paper60.X18ModelWork.YangModel
