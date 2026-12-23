import Paper60.SectionEight.X1Covers
import Paper60.Level63Lifts
import Paper60.X21HyperellipticWork.FunctionField
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-! The meromorphic function fields of the natural covers of the four remaining `X₁` curves. -/

namespace Paper60.SectionEight.X1Fields

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.Analytic Paper60.ClaudeWork.DescentModular Paper60.SectionEight.X1Covers
open NormalizerLean (pmOne)
open scoped IntermediateField MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}

abbrev X1Field (N : ℕ) := MeromorphicFunction (Curve (X1Group N))
abbrev DeltaField {N : ℕ} (D : Subgroup (ZMod N)ˣ) :=
  MeromorphicFunction (Curve (gammaDelta N D))

/-- The pullback from the intermediate curve along the natural modular cover. -/
def pullback (hD : pmOne N ≤ D) : DeltaField D →ₐ[ℂ] X1Field N :=
  comapₐ (forget hD) (forget hD).holomorphic (forget hD).nonconstant

/-- The algebra structure on the upper function field induced by pullback. -/
@[instance_reducible]
def pullbackAlgebra (hD : pmOne N ≤ D) : Algebra (DeltaField D) (X1Field N) :=
  (pullback hD).toRingHom.toAlgebra

theorem finrank_pullback (hD : pmOne N ≤ D) :
    letI := pullbackAlgebra hD
    Module.finrank (DeltaField D) (X1Field N) = degree (forget hD) := by
  let := (X1Group N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let := (gammaDelta N D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : Algebra (DeltaField D) (X1Field N) := pullbackAlgebra hD
  exact finrank_meromorphicFunction_eq_degree (forget hD) rfl

theorem finrank_x1_x0_22 :
    letI := pullbackAlgebra (le_top : pmOne 22 ≤ ⊤)
    Module.finrank (DeltaField (⊤ : Subgroup (ZMod 22)ˣ)) (X1Field 22) = 5 :=
  (finrank_pullback le_top).trans cover_22.1

theorem finrank_x1_x0_30 :
    letI := pullbackAlgebra (le_top : pmOne 30 ≤ ⊤)
    Module.finrank (DeltaField (⊤ : Subgroup (ZMod 30)ˣ)) (X1Field 30) = 4 :=
  (finrank_pullback le_top).trans cover_30.1

/-- A natural unramified double cover by `X₁(N)` is a square-root extension whose
radicand has even order at every place of the base. -/
theorem exists_squareRoot_presentation (hD : pmOne N ≤ D)
    (hdeg : degree (forget hD) = 2) (hcover : IsCoveringMap (forget hD)) :
    letI := pullbackAlgebra hD
    ∃ (w : X1Field N) (a : DeltaField D), a ≠ 0 ∧ w ^ 2 = pullback hD a ∧
      (DeltaField D)⟮w⟯ = ⊤ ∧ ∀ P : Place ℂ (DeltaField D), Even (P.ord a) := by
  let := (X1Group N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let := (gammaDelta N D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : Algebra (DeltaField D) (X1Field N) := pullbackAlgebra hD
  have : CharZero (DeltaField D) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (DeltaField D)).injective
  have hrank := (finrank_pullback hD).trans hdeg
  obtain ⟨w, -, hwb, ⟨a, hwa⟩, hgen⟩ :=
    IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two
      (E := (⊤ : IntermediateField (DeltaField D) (X1Field N)))
      (by rw [IntermediateField.finrank_top', hrank])
  change w ^ 2 = pullback hD a at hwa
  have hwn : w ≠ 0 := fun h => hwb (h ▸ zero_mem _)
  have han : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at hwa
    rw [pow_two, mul_eq_zero] at hwa
    exact hwa.elim hwn hwn
  refine ⟨w, a, han, hwa, hgen, fun P => ?_⟩
  let f := forget hD
  obtain ⟨y, rfl⟩ := place_surjective P
  obtain ⟨x, rfl⟩ := f.surjective y
  have hunram := (ramificationDegree_eq_zero_iff f).mp
    (f.isCoveringMap_iff_ramificationDegree_eq_zero.mp hcover) x
  have hord : order x (pullback hD a) = order (f x) a := by
    simpa only [pullback, comapₐ_apply, order_apply, hunram, Nat.cast_one, mul_one] using
      meromorphicOrderAt_finitePart_comap f f.holomorphic f.nonconstant a x
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((order x).ne_top_iff.mpr hwn)
  have h : order (f x) a = ((n + n : ℤ) : WithTop ℤ) := by
    rw [← hord, ← hwa, pow_two, AddValuation.map_mul, ← hn]
    norm_cast
  have h' := (coe_ord_place (f x) han).trans h
  exact ⟨n, by exact_mod_cast h'⟩

/-- The actual field of `X₁(21)` lies in an unramified square-root tower above the paper's
explicit octic. The variables `x,y` generate the intermediate field. -/
theorem squareRoot_presentation_21 :
    letI := pullbackAlgebra pmOne_le_delta21
    ∃ (x y a : DeltaField X21HyperellipticWork.delta21) (w : X1Field 21),
      Transcendental ℂ x ∧ y ^ 2 = X21HyperellipticWork.OcticModel.f21 x ∧ ℂ⟮x, y⟯ = ⊤ ∧
      a ≠ 0 ∧ w ^ 2 = pullback pmOne_le_delta21 a ∧
      (DeltaField X21HyperellipticWork.delta21)⟮w⟯ = ⊤ ∧
      ∀ P : Place ℂ (DeltaField X21HyperellipticWork.delta21), Even (P.ord a) := by
  obtain ⟨x, y, hx, hxy, hgen⟩ := X21HyperellipticWork.FunctionField.exists_octic_generators
  obtain ⟨w, a, hn, hw, hwgen, heven⟩ :=
    exists_squareRoot_presentation pmOne_le_delta21 cover_21.1 cover_21.2
  exact ⟨x, y, a, w, hx, hxy, hgen, hn, hw, hwgen, heven⟩

/-- The actual field of `X₁(24)` lies in an unramified square-root tower above the explicit
plane quartic `G₂` for the intermediate curve. -/
theorem squareRoot_presentation_24 :
    letI := pullbackAlgebra pmOne_le_delta24
    ∃ (x y a : DeltaField L24B.D24) (w : X1Field 24),
      Transcendental ℂ x ∧ MvPolynomial.aeval ![x, y, 1] L24B.G2P = 0 ∧ ℂ⟮x, y⟯ = ⊤ ∧
      a ≠ 0 ∧ w ^ 2 = pullback pmOne_le_delta24 a ∧
      (DeltaField L24B.D24)⟮w⟯ = ⊤ ∧
      ∀ P : Place ℂ (DeltaField L24B.D24), Even (P.ord a) := by
  obtain ⟨w, a, hn, hw, hwgen, heven⟩ :=
    exists_squareRoot_presentation pmOne_le_delta24 cover_24.1 cover_24.2
  exact ⟨L24B.rX / L24B.rT, L24B.rS / L24B.rT, a, w, L24B.model24.1, L24B.model24.2.1,
    L24B.hgen24, hn, hw, hwgen, heven⟩

end

end Paper60.SectionEight.X1Fields

#print axioms Paper60.SectionEight.X1Fields.finrank_x1_x0_22
#print axioms Paper60.SectionEight.X1Fields.finrank_x1_x0_30
#print axioms Paper60.SectionEight.X1Fields.squareRoot_presentation_21
#print axioms Paper60.SectionEight.X1Fields.squareRoot_presentation_24
