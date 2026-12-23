import CheckIntersectionCauchyAnalytic

/-! # Evaluation of the finite interpolation formula on and off the diagonal -/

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

variable {d : ℕ} {o x v : Place K F} {P : Fin d → Place K F} {h t : F} {c : K}

/-- The coefficient of the Cauchy differential at x in the differential dt.
The last variable v is the moving pole. -/
def Frame.coeff (o : Place K F) (t : F) (x v : Place K F) : K :=
  x.evalAt (Place.diffCoeff t (f.kernel hfg o v))

theorem Frame.value_kernel (ho : ∀ i, f.point i ≠ o)
    (hv : ∀ i, f.point i ≠ v) (hxo : x ≠ o) (hxv : x ≠ v)
    (ht : x.ord (t - algebraMap K F c) = 1) :
    value x (f.kernel hfg o v) = x.evalAt ((t - algebraMap K F c) / x.dCoordFn) *
      f.coeff hfg o t x v :=
  (value_diffCoeff_of_simple_zero hfg ht (f.kernel_regular hfg ho hv hxo hxv)).2

theorem Frame.coeff_mem (ho : ∀ i, f.point i ≠ o)
    (hv : ∀ i, f.point i ≠ v) (hxo : x ≠ o) (hxv : x ≠ v)
    (ht : x.ord t = 1) :
    Place.diffCoeff t (f.kernel hfg o v) ∈ x.toValuationSubring :=
  (value_diffCoeff_of_simple_zero hfg (show x.ord (t - algebraMap K F 0) = 1 by simpa using ht)
    (f.kernel_regular hfg ho hv hxo hxv)).1

theorem Frame.value_kernel_sum (ho : ∀ i, f.point i ≠ o)
    (hP : ∀ i j, f.point j ≠ P i) (hxo : x ≠ o) (hxP : ∀ i, x ≠ P i)
    (ht : x.ord (t - algebraMap K F c) = 1) (a : Fin d → K) :
    value x (∑ i, a i • f.kernel hfg o (P i)) =
      x.evalAt ((t - algebraMap K F c) / x.dCoordFn) * ∑ i, a i * f.coeff hfg o t x (P i) := by
  have hf := hfg
  obtain ⟨z,hz,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  rw [(value_lincomb x Finset.univ a (fun i ↦ f.kernel hfg o (P i))
    (fun i ↦ f.kernel_regular hfg ho (hP i) hxo (hxP i))).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [f.value_kernel hfg ho (hP i) hxo (hxP i) ht, mul_left_comm]

/-- At the pole the product is regular, and the interpolation numerator
in the rational coordinate is one. -/
theorem Frame.interpolation_diagonal (ho : ∀ i, f.point i ≠ o)
    (hx : ∀ i, f.point i ≠ x) (hxo : x ≠ o)
    (hP : ∀ i j, f.point j ≠ P i) (hxP : ∀ i, x ≠ P i)
    (ht : x.ord (t - algebraMap K F c) = 1) {a : Fin d → K}
    (hm : (t - algebraMap K F c) • f.kernel hfg o x =
      ∑ i, a i • f.kernel hfg o (P i)) :
    ∑ i, a i * f.coeff hfg o t x (P i) = 1 := by
  classical
  have hf := hfg
  obtain ⟨z,hz,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have he : t - algebraMap K F c ≠ 0 := by
    intro hz
    rw [hz,x.ord_zero] at ht
    exact zero_ne_one ht
  have hs := f.kernel_spec hfg ho hx
  obtain ⟨hn,hv⟩ := value_smul_of_simple_zero x he ht (hs.1 x)
  rw [hm, f.value_kernel_sum hfg ho hP hxo hxP ht a, hs.2.1] at hv
  simpa only [difference, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hxo, sub_zero, Int.cast_one] using mul_left_cancel₀ hn hv

/-- At a regular point evaluate the finite interpolation formula in any
rational coordinate which is unramified there. -/
theorem Frame.interpolation_value (ho : ∀ i, f.point i ≠ o)
    (hv : ∀ i, f.point i ≠ v) (hxo : x ≠ o) (hxv : x ≠ v)
    (hP : ∀ i j, f.point j ≠ P i) (hxP : ∀ i, x ≠ P i)
    (ht : x.ord (t - algebraMap K F c) = 1) (hh : h ∈ x.toValuationSubring)
    {b : K} {a : Fin d → K} (hm : (h - algebraMap K F b) • f.kernel hfg o v =
      ∑ i, a i • f.kernel hfg o (P i)) :
    (x.evalAt h - b) * f.coeff hfg o t x v = ∑ i, a i * f.coeff hfg o t x (P i) := by
  have hf := hfg
  obtain ⟨z,hz,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hω := mem_of_ord_nonneg x (f := x.differentialCoeff (f.kernel hfg o v))
    (f.kernel_regular hfg ho hv hxo hxv)
  have he : value x ((h - algebraMap K F b) • f.kernel hfg o v) =
      (x.evalAt h - b) * value x (f.kernel hfg o v) := by
    rw [value, x.differentialCoeff_smul,
      x.evalAt_mul_of_mem (isRational x) (sub_mem hh (x.algebraMap_mem' b)) hω,
      sub_eq_add_neg, ← map_neg, evalAt_add x (isRational x) hh (x.algebraMap_mem' (-b)),
      x.evalAt_algebraMap, ← sub_eq_add_neg]
    rfl
  rw [hm, f.value_kernel_sum hfg ho hP hxo hxP ht a,
      f.value_kernel hfg ho hv hxo hxv ht, mul_left_comm (x.evalAt h - b)] at he
  exact mul_left_cancel₀ (value_D_of_simple_zero hfg ht).1 he.symm

#print axioms Frame.coeff_mem
#print axioms Frame.interpolation_diagonal
#print axioms Frame.interpolation_value

end
end Paper60.OggPort.Cauchy
