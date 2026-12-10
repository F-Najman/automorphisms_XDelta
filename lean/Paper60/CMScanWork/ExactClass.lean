import Paper60.CMScanWork.ReducedLoop
import Paper60.CMScanWork.Primitive

/-! # ExactClass: each scan bucket counts the class number

For an imaginary quadratic field `K` of discriminant `-D` with `3 ≤ D ≤ H`, the bucket
`bucket H D` of triples emitted by the bounded C loops has exactly `h(K)` elements.

* `ReducedLoop.result` identifies the bucket with the image of `reducedForms D` under the
  coefficient-triple equivalence `BinaryQuadraticForm.equivProd`.
* `isFundamentalDiscr_discr` makes `-D` fundamental, so `Primitive.result` gives
  `primitiveReducedForms D = reducedForms D`.
* Tau Ceti's `classNumber_eq_card_primitiveReducedForms_of_discr_eq` identifies `h(K)` with
  `#(primitiveReducedForms D)` for any degree-two field of discriminant `-D`. -/

namespace Paper60.CMScanWork.ExactClass

open TauCeti Paper60.CMScanSpec

/-- The bucket is the image of the reduced forms under the coefficient-triple equivalence. -/
theorem bucket_eq_map (H D : ℕ) (hD : 3 ≤ D) (hDH : D ≤ H) :
    bucket H D = (reducedForms D).map BinaryQuadraticForm.equivProd.toEmbedding := by
  ext t
  rw [Finset.mem_map_equiv, ← ReducedLoop.result H D hD hDH]
  rfl

/-- The bucket has as many elements as there are reduced forms of discriminant `-D`. -/
theorem card_bucket (H D : ℕ) (hD : 3 ≤ D) (hDH : D ≤ H) :
    (bucket H D).card = (reducedForms D).card := by
  rw [bucket_eq_map H D hD hDH, Finset.card_map]

universe u

theorem result : Goal.ExactClass.{u} := by
  intro K _ _ hK H D hD hDH hdisc
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) :=
    hdisc ▸ Multiquadratic.isFundamentalDiscr_discr hK
  rw [card_bucket H D hD hDH, ← Primitive.result D hfund,
    BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdisc]

end Paper60.CMScanWork.ExactClass
