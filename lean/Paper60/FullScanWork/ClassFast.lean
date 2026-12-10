import Paper60.FullScanTargets
import Paper60.CMScanWork.ExactClass
import Paper60.FullScanWork.Class69

/-! # ClassFast: the checker's class numbers are reduced-form counts

For `3 ≤ D ≤ 10^7` with `-D` fundamental,
`classBound D = #(bucket (10^7) D) = #(reducedForms D) = #(primitiveReducedForms D)`
(`ExactClass.card_bucket` from `ReducedLoop`, then `Primitive.result`).

Semantic bridge to a per-discriminant count: `hcl D := #(abSet D (Nat.sqrt D))`
(pairs `(a,b)` of reduced forms, `O(D)` work) equals both `classBound D` and the
Tau Ceti count of primitive reduced forms (`classBound_eq_hcl`, `primitive_card_eq_hcl`).
Batch computations should use a verified sieve and compare against `hcl`. -/

namespace Paper60.FullScanWork.ClassFast

open TauCeti Paper60.CMScanSpec Paper60.FullScanSpec

/-- The frozen stage goal. -/
theorem result : Goal.ClassFast := by
  intro D hD hD7 hfund
  simp only [classBound, hD7, ↓reduceIte]
  rw [CMScanWork.ExactClass.card_bucket (10^7) D hD hD7, ← CMScanWork.Primitive.result D hfund]

/-- `Nat.sqrt D` is an admissible search bound for `Class69.abSet`. -/
theorem sqrt_ok (D : ℕ) : D < 3 * (Nat.sqrt D + 1)^2 := by
  have h := Nat.lt_succ_sqrt D
  nlinarith

/-- Per-discriminant reduced-form count (reflected, kernel-evaluable). -/
def hcl (D : ℕ) : ℕ := (Class69.abSet D (Nat.sqrt D)).card

theorem classBound_eq_hcl (D : ℕ) (hD : 3 ≤ D) (hD7 : D ≤ 10^7) : classBound D = hcl D :=
  Class69.classBound_eq D _ hD hD7 (sqrt_ok D)

theorem primitive_card_eq_hcl (D : ℕ) (hD : 3 ≤ D) (hD7 : D ≤ 10^7)
    (hfund : Int.IsFundamentalDiscr (-(D:ℤ))) :
    (primitiveReducedForms D).card = hcl D := by
  rw [← result D hD hD7 hfund, classBound_eq_hcl D hD hD7]

/-- `abSet` with any admissible bound has the same size (useful for sieves/tables). -/
theorem abSet_card_eq (D s : ℕ) (hD : 3 ≤ D) (hD7 : D ≤ 10^7) (hs : D < 3 * (s+1)^2) :
    (Class69.abSet D s).card = hcl D := by
  rw [← Class69.classBound_eq D s hD hD7 hs, classBound_eq_hcl D hD hD7]

example : hcl 23 = 3 := by decide +kernel
example : hcl 163 = 1 := by decide +kernel

end Paper60.FullScanWork.ClassFast
