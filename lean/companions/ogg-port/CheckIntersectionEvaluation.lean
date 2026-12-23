import CheckIntersectionCauchy
import CheckTateFaithfulness
import Theorems.Thm_AlgebraicCurve_Place_evalAt_trace_eq_sum_fiber

/-! # Evaluation of differential traces on unramified fibres

Use the residue trace formula on functions regular along the fibre, including
functions vanishing at some of its points. For a regular differential the
denominator is the pullback of the chosen local coordinate differential.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Paper60.OggHecke
open P2MW.S_AlgebraicCurve_Differential_correspondence_mem_regularDifferentials.AlgebraicCurve
open P2MW.S_AlgebraicCurve_Place_evalAt_trace_eq_sum_fiber.AlgebraicCurve.TraceValueProof
open P2MW.S_AlgebraicCurve_Place_evalAt_trace_eq_sum_fiber.AlgebraicCurve.TraceValueProof.Assembly
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof

noncomputable section
variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [IsCurveOver K T]

local notation "ΩF" => Ω[F⁄K]
local notation "ΩT" => Ω[T⁄K]
local notation "Reg" => ↥(regularDifferentials K F)

attribute [local instance] IsCurveOver.instNontrivialKaehler IsCurveOver.instFiniteResidue
  IsCurveOver.toHasPrincipalDivisors

omit [CharZero K] in
/-- The weighted trace evaluation holds for every function regular at
the points of the fibre, including functions with zeros there. -/
theorem evalAt_trace_of_mem [Algebra F T] [IsScalarTower K F T]
    [FiniteDimensional F T] [Algebra.IsSeparable F T] (x : Place K F) (g : T)
    (hg : ∀ w ∈ x.fiber T, g ∈ w.toValuationSubring) :
    x.evalAt (Algebra.trace F T g) = ∑ w ∈ x.fiber T, w.ramificationIndex F • w.evalAt g := by
  classical
  by_cases hg0 : g = 0
  · subst g
    have hz {E : Type} [Field E] [Algebra K E] (w : Place K E) : w.evalAt 0 = 0 := by
      simpa only [map_zero] using w.evalAt_algebraMap_eq 0
    simp only [map_zero, hz, smul_zero, Finset.sum_const_zero]
  have hx := (Place.isRational_iff_deg_eq_one x).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed x)
  have hw (w : Place K T) (_ : w ∈ x.fiber T) :=
    (Place.isRational_iff_deg_eq_one w).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w)
  obtain ⟨c, rfl⟩ := Place.exists_integralClosureAt_of_ord_fiber_nonneg (v := x) hg0
    (fun w h => Place.TraceDifferentBound.ord_nonneg_of_mem' w (hg w h))
  have htrace : Algebra.trace F T (algebraMap (Place.integralClosureAt T x) T c) =
      algebraMap x.toValuationSubring F
        (Algebra.trace x.toValuationSubring (Place.integralClosureAt T x) c) := by
    rw [← Algebra.algebraMap_intTrace (A := x.toValuationSubring) (K := F) (L := T)
      (B := Place.integralClosureAt T x), Algebra.intTrace_eq_trace]
  apply x.algebraMap_residueField_injective
  rw [htrace, algebraMap_evalAt_coe x hx, residue_trace_eq_sum_evalAt hx hw c, map_sum]
  exact Finset.sum_congr rfl fun w _ => (map_nsmul _ _ _).symm

variable (hfg : ∃ t : F, Transcendental K t ∧
  FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
  (φ : F →ₐ[K] T) (hφ : φ.toRingHom.IsIntegral) (hfφ : FiniteAlong K φ)

omit [IsCurveOver K F] in
include hfg hfφ in
/-- The pulled back local differential has a unit coefficient at an
unramified point. -/
theorem unramified_dCoord (x : Place K F) (w : Place K T)
    (hw : Place.restrictAlong φ hφ w = x) (he : Place.ramificationIndexAlong φ w = 1) :
    let d := w.differentialCoeff (Differential.pullbackAlong φ x.dCoord)
    d ≠ 0 ∧ w.ord d = 0 ∧ d ∈ w.toValuationSubring ∧
      value w (Differential.pullbackAlong φ x.dCoord) ≠ 0 := by
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  obtain ⟨t, ht, hfd⟩ := id hfg'
  let : Algebra.EssFiniteType K T := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let : w.DCoordGenerates := dCoordGenerates_of_isCurveOver w
  have hπ : w.ord (φ x.dCoordFn) = 1 := by
    let := algebraAlong φ
    have := isScalarTower_along φ
    have := isIntegral_along φ hφ
    change w.restrict F = x at hw
    change w.ramificationIndex F = 1 at he
    change w.ord (algebraMap F T x.dCoordFn) = 1
    rw [Place.ord_restrict, hw, he, Place.ord_dCoordFn, Nat.cast_one, one_mul]
  have hne : φ x.dCoordFn ≠ 0 := by
    intro hz
    rw [hz, Place.ord_zero] at hπ
    exact zero_ne_one hπ
  obtain ⟨δ, hδ, ho, hd⟩ := Place.LocalDerivation.exists_D_eq_smul_D_of_ord_pos
    w hfg' w.ord_dCoordFn hne (by rw [hπ]; exact zero_lt_one)
  rw [hπ, sub_self] at ho
  have hc : Differential.pullbackAlong φ x.dCoord = δ • w.dCoord := by
    rw [x.dCoord_eq_D_dCoordFn, Differential.pullbackAlong_D, w.dCoord_eq_D_dCoordFn, hd]
  have hm := Place.TraceDifferentBound.mem_of_ord_nonneg' w hδ ho.ge
  have hr := (Place.isRational_iff_deg_eq_one w).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w)
  simp only [value, w.differentialCoeff_unique hc]
  exact ⟨hδ, ho, hm, fun hz => ho.not_gt (ord_pos_of_evalAt_eq_zero w hr hδ hm hz)⟩

include hfg hfφ in
/-- Trace of a regular differential at an unramified fibre, normalized
by the pullback of the coordinate at the base point. -/
theorem value_traceAlong_of_unramified (x : Place K F)
    (hun : ∀ w ∈ Place.fiberAlong φ hφ x, Place.ramificationIndexAlong φ w = 1)
    {η : ΩT} (hη : η ∈ regularDifferentials K T) :
    value x (Differential.traceAlong φ η) =
      ∑ w ∈ Place.fiberAlong φ hφ x, value w η / value w (Differential.pullbackAlong φ x.dCoord) := by
  classical
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  obtain ⟨t, ht, hfd⟩ := id hfg'
  obtain ⟨s, hs, hfs⟩ := id hfg
  let : Algebra.EssFiniteType K T := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hs hfs
  let : ∀ w : Place K T, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let : x.DCoordGenerates := dCoordGenerates_of_isCurveOver x
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hsep := separableAlong_of_charZero φ hφ
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have : FiniteDimensional F T := hfφ
  have : Algebra.IsSeparable F T := hsep
  let θ := Differential.pullbackAlong φ x.dCoord
  have hθ : θ ≠ 0 := by
    obtain ⟨w, hw⟩ := Place.exists_restrict_eq (M := T) x
    have hu := unramified_dCoord hfg φ hφ hfφ x w hw (hun w (Place.mem_fiberAlong.mpr hw))
    intro hz
    apply hu.1
    exact w.differentialCoeff_unique (hz.trans (zero_smul _ _).symm)
  obtain ⟨g, hg⟩ :=
    (finrank_eq_one_iff_of_ne_zero' _ hθ).mp (IsCurveOver.finrank_kaehler (K := K) (F := T)) η
  have hmem (w : Place K T) (hw : w ∈ Place.fiberAlong φ hφ x) :
      g ∈ w.toValuationSubring := by
    obtain ⟨hd, ho, -⟩ := unramified_dCoord hfg φ hφ hfφ x w
      (Place.mem_fiberAlong.mp hw) (hun w hw)
    have h := differentialCoeff_mem hη w
    rw [← hg, w.differentialCoeff_smul] at h
    have hinv := Place.TraceDifferentBound.mem_of_ord_nonneg' w (inv_ne_zero hd)
      (by rw [Place.ord_inv, ho, neg_zero])
    exact (mul_inv_cancel_right₀ hd g) ▸ mul_mem h hinv
  have htr : value x (Differential.traceAlong φ η) = x.evalAt (Algebra.trace F T g) := by
    rw [← hg, show θ = Differential.pullbackAlong φ x.dCoord from rfl, Differential.traceAlong_smul_pullbackAlong φ hsep, value,
      x.differentialCoeff_unique rfl]
  rw [htr, evalAt_trace_of_mem x g hmem]
  refine Finset.sum_congr rfl fun w hw => ?_
  have h1 : w.ramificationIndex F = 1 := hun w hw
  obtain ⟨-, -, hd, hn⟩ := unramified_dCoord hfg φ hφ hfφ x w
    (Place.mem_fiberAlong.mp hw) (hun w hw)
  rw [h1, one_smul, eq_div_iff hn, ← hg]
  unfold value
  rw [w.differentialCoeff_smul, w.evalAt_mul_of_mem (isRational w) (hmem w hw) hd]

include hfg hfφ in
/-- Evaluation of one regular correspondence as the sum of its local
contributions. Only the trace leg must be unramified above the point. -/
theorem value_correspondence_of_unramified (ψ : F →ₐ[K] T)
    (hψ : ψ.toRingHom.IsIntegral) (hfψ : FiniteAlong K ψ)
    (x : Place K F)
    (hun : ∀ w ∈ Place.fiberAlong φ hφ x, Place.ramificationIndexAlong φ w = 1)
    (ω : Reg) :
    value x (Differential.correspondence φ ψ ω) =
      ∑ w ∈ Place.fiberAlong φ hφ x, value w (Differential.pullbackAlong ψ ω) /
        value w (Differential.pullbackAlong φ x.dCoord) :=
  value_traceAlong_of_unramified hfg φ hφ hfφ x hun
    (Differential.CorrespondenceRegular.pullbackAlong_mem ψ hψ hfψ hfg ω.property)

omit [IsAlgClosed K] [CharZero K] [IsCurveOver K F] in
/-- Each diagonal entry of the matrix in the frame basis is one evaluation. -/
theorem Frame.trace_eq_sum {n : ℕ} (f : Frame K F n) (D : Module.End K Reg) :
    LinearMap.trace K Reg D = ∑ i, value (f.point i) (D (f.basis i)) := by
  rw [LinearMap.trace_eq_matrix_trace K f.basis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, f.basis_repr]

include hfg hfφ in
/-- Expand the leftmost correspondence of a composition on a frame
whose fibres avoid ramification of the trace map. -/
theorem Frame.trace_left_correspondence {n : ℕ} (f : Frame K F n)
    (ψ : F →ₐ[K] T) (hψ : ψ.toRingHom.IsIntegral) (hfψ : FiniteAlong K ψ)
    (hun : ∀ i, ∀ w ∈ Place.fiberAlong φ hφ (f.point i), Place.ramificationIndexAlong φ w = 1)
    (D E : Module.End K Reg)
    (hD : ∀ ω : Reg, (D ω : ΩF) = Differential.correspondence φ ψ ω) :
    LinearMap.trace K Reg (D * E) =
      ∑ i, ∑ w ∈ Place.fiberAlong φ hφ (f.point i),
        value w (Differential.pullbackAlong ψ (E (f.basis i))) /
          value w (Differential.pullbackAlong φ (f.point i).dCoord) := by
  rw [f.trace_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, hD]
  exact value_correspondence_of_unramified hfg φ hφ hfφ ψ hψ hfψ _ (hun i) _

section Complex

variable {F T R : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [Field R] [Algebra ℂ R] [IsCurveOver ℂ R]

/-- The diagonal trace of the two regular differential correspondences
occurring in the period comparison, expressed as a sum over the fibres
of the first leg. The intermediate curve fields may be different. -/
theorem Frame.trace_correspondence_mul {n : ℕ} (f : Frame ℂ F n)
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
    (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ)
    (η θ : F →ₐ[ℂ] R) (hη : η.toRingHom.IsIntegral) (hθ : θ.toRingHom.IsIntegral)
    (hfθ : FiniteAlong ℂ θ)
    (hun : ∀ i, ∀ w ∈ Place.fiberAlong φ hφ (f.point i), Place.ramificationIndexAlong φ w = 1) :
    LinearMap.trace ℂ _
      (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ *
        regularDifferentialCorrespondence F R hfg η θ hη hθ hfθ) =
      ∑ i, ∑ w ∈ Place.fiberAlong φ hφ (f.point i),
        value w (Differential.pullbackAlong ψ (Differential.correspondence η θ (f.basis i))) /
          value w (Differential.pullbackAlong φ (f.point i).dCoord) :=
  Frame.trace_left_correspondence hfg φ hφ hfφ f ψ hψ hfψ hun
    (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ)
    (regularDifferentialCorrespondence F R hfg η θ hη hθ hfθ) (fun _ => rfl)

end Complex

#print axioms evalAt_trace_of_mem
#print axioms unramified_dCoord
#print axioms value_traceAlong_of_unramified
#print axioms value_correspondence_of_unramified
#print axioms Frame.trace_eq_sum
#print axioms Frame.trace_left_correspondence
#print axioms Frame.trace_correspondence_mul

end
end Paper60.OggPort.Cauchy
