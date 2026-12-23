import CheckIntersectionCauchyBranches
import Theorems.Thm_AlgebraicCurve_Place_ord_diffCoeff_D_nonneg
import Theorems.Thm_AlgebraicCurve_Place_ordDiff_eq_ord_diffCoeff
import Theorems.Thm_AlgebraicCurve_Place_diffCoeff_smul_D_of_ord_ne_zero

/-! # Evaluation in the differential of a local coordinate -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open P2MW.S_AlgebraicCurve_exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero.ThirdKindResidueDivisor.Place
noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
  [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
local notation "Reg" => ↥(regularDifferentials K F)
local notation "ΩF" => Ω[F⁄K]


variable {n : ℕ} (f : Frame K F n)
variable (hfg : ∃ x : F, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)

variable {h : F} {c : K} {v : Place K F}

include hfg in
omit [HasCanonicalDivisor (K := K) (F := F)] in
/-- The first coefficient in a uniformizer agrees with the value of the differential. -/
theorem value_D_of_simple_zero (hv : v.ord h = 1) :
    v.evalAt (h / v.dCoordFn) ≠ 0 ∧ value v (D K F h) = v.evalAt (h / v.dCoordFn) := by
  obtain ⟨x,hx,hfd⟩ := hfg
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hh : h ≠ 0 := by
    intro he
    rw [he,v.ord_zero] at hv
    exact zero_ne_one hv
  let g := h / v.dCoordFn
  have ht := dCoordFn_ne_zero v
  have hg : v.ord g = 0 := by
    rw [show g = h * v.dCoordFn⁻¹ from div_eq_mul_inv _ _,
        v.ord_mul hh (inv_ne_zero ht), hv, v.ord_inv, v.ord_dCoordFn]
    norm_num
  have hg' := mem_of_ord_nonneg v hg.ge
  have hDg : 0 ≤ v.ordDifferential (D K F g) := by
    rw [← v.ordDiff_eq_ordDifferential, Place.ordDiff_eq_ord_diffCoeff x v v.ord_dCoordFn]
    exact Place.ord_diffCoeff_D_nonneg x v v.ord_dCoordFn hg.ge
  have he : D K F h = v.dCoordFn • D K F g + g • v.dCoord := by
    rw [v.dCoord_eq_D_dCoordFn, ← Derivation.leibniz, show v.dCoordFn * g = h from
      mul_div_cancel₀ _ ht]
  have hmem := (neg_one_le_ordDifferential_iff v (D K F g)).mp (by omega)
  have hz : v.evalAt (v.dCoordFn * v.differentialCoeff (D K F g)) = 0 :=
    resAt_eq_zero_of_ordDifferential_nonneg v hDg
  refine ⟨v.evalAt_ne_zero_of_ord_eq_zero (isRational v) (div_ne_zero hh ht) hg,?_⟩
  rw [value, he,
      P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof.differentialCoeff_add,
      v.differentialCoeff_smul, v.differentialCoeff_smul, v.differentialCoeff_dCoord, mul_one]
  rw [show v.dCoordFn * v.differentialCoeff (D K F g) = resFn v (D K F g) from rfl,
      evalAt_add v (isRational v) hmem hg', show v.evalAt (resFn v (D K F g)) = 0 from hz, zero_add]

include hfg in
omit [HasCanonicalDivisor (K := K) (F := F)] in
/-- Read a regular differential using the local rational coordinate h, so that
the resulting coefficient is evaluated from one fixed element of the field. -/
theorem value_diffCoeff_of_simple_zero (hv : v.ord (h - algebraMap K F c) = 1)
    {ω : ΩF} (hω : 0 ≤ v.ordDifferential ω) :
    Place.diffCoeff h ω ∈ v.toValuationSubring ∧
    value v ω = v.evalAt ((h - algebraMap K F c) / v.dCoordFn) * v.evalAt (Place.diffCoeff h ω) := by
  obtain ⟨_,hvD⟩ := value_D_of_simple_zero hfg hv
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at hvD
  obtain ⟨x,hx,hfd⟩ := hfg
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hrepr : Place.diffCoeff h ω • D K F h = ω := by
    have := Place.diffCoeff_smul_D_of_ord_ne_zero x v (ne_zero_of_eq_one hv) ω
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    exact Place.diffCoeff_smul_D ⟨_,this.symm⟩
  have ho := Place.ordDiff_D_eq_ord_sub_one x v (ne_zero_of_eq_one hv)
  rw [map_sub, Derivation.map_algebraMap, sub_zero, v.ordDiff_eq_ordDifferential, hv, sub_self] at ho
  have hreg : Place.diffCoeff h ω ∈ v.toValuationSubring := by
    have hne := Place.D_ne_zero_of_ord_ne_zero x v (ne_zero_of_eq_one hv)
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at hne
    by_cases hz : Place.diffCoeff h ω = 0
    · rw [hz]; exact zero_mem _
    apply mem_of_ord_nonneg
    have hh := v.ordDifferential_smul hz (differentialCoeff_ne_zero v hne)
    rw [hrepr,ho,add_zero] at hh
    exact hh ▸ hω
  have hm : v.differentialCoeff (D K F h) ∈ v.toValuationSubring := by
    exact mem_of_ord_nonneg v ho.ge
  refine ⟨hreg,?_⟩
  have hh := v.differentialCoeff_smul (Place.diffCoeff h ω) (D K F h)
  rw [hrepr] at hh
  rw [value, hh, v.evalAt_mul_of_mem (isRational v) hreg hm, mul_comm, ← hvD]
  rfl

variable {d : ℕ} {o : Place K F} {P Q : Fin d → Place K F}

/-- The Cauchy matrix in the same rational coordinate at every moving place. -/
def Frame.coordinateMatrix (o : Place K F) (P Q : Fin d → Place K F) (h : F) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun j i ↦ (Q j).evalAt (Place.diffCoeff h (f.kernel hfg o (P i)))

theorem Frame.coordinateMatrix_mul (s : SimpleFibers f o P Q (h - algebraMap K F c)) :
    f.coordinateMatrix hfg o P Q h * f.residueMatrix hfg o P Q (h - algebraMap K F c) = 1 := by
  let L := fun j ↦ (Q j).evalAt ((h - algebraMap K F c) / (Q j).dCoordFn)
  have he : Matrix.diagonal L * f.coordinateMatrix hfg o P Q h = f.cauchyMatrix hfg o P Q := by
    ext j i
    rw [Matrix.diagonal_mul]
    exact (value_diffCoeff_of_simple_zero hfg (s.ord_zero j)
      (f.kernel_regular hfg s.base (s.pole i) (s.zero_ne j) (s.disjoint j i))).2.symm
  have hn (j : Fin d) : L j ≠ 0 := (value_D_of_simple_zero hfg (s.ord_zero j)).1
  have hM : Matrix.diagonal L * (f.coordinateMatrix hfg o P Q h *
      f.residueMatrix hfg o P Q (h - algebraMap K F c)) = Matrix.diagonal L * 1 := by
    rw [← Matrix.mul_assoc, he, Matrix.mul_one, f.cauchyMatrix_mul hfg s]
  ext i j
  have hh := congrArg (fun M ↦ M i j) hM
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul] at hh
  exact mul_left_cancel₀ (hn i) hh

theorem Frame.coordinateMatrix_isUnit_det (s : SimpleFibers f o P Q (h - algebraMap K F c)) :
    IsUnit (f.coordinateMatrix hfg o P Q h).det := by
  have hd := congrArg Matrix.det (f.coordinateMatrix_mul hfg s)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)

theorem Frame.interpolate_coordinate (s : SimpleFibers f o P Q (h - algebraMap K F c)) (j : Fin d) :
    (h - algebraMap K F c) • f.kernel hfg o (Q j) =
      ∑ i, (f.coordinateMatrix hfg o P Q h)⁻¹ i j • f.kernel hfg o (P i) := by
  rw [Matrix.inv_eq_right_inv (f.coordinateMatrix_mul hfg s)]
  exact f.expand_smul_kernel hfg s j

#print axioms value_D_of_simple_zero
#print axioms value_diffCoeff_of_simple_zero
#print axioms Frame.coordinateMatrix_mul
#print axioms Frame.coordinateMatrix_isUnit_det
#print axioms Frame.interpolate_coordinate

end
end Paper60.OggPort.Cauchy
