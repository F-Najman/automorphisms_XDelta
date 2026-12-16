import CheckIntersectionCauchy

/-! # The Cauchy differential at a pair of places -/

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

section Local

variable [∀ v : Place K F, v.DCoordGenerates]

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem value_sub (x : Place K F) {ω η : ΩF}
    (hω : 0 ≤ x.ordDifferential ω) (hη : 0 ≤ x.ordDifferential η) :
    value x (ω - η) = value x ω - value x η := by
  have hw := mem_of_ord_nonneg x (f := x.differentialCoeff ω) hω
  have he := mem_of_ord_nonneg x (f := x.differentialCoeff η) hη
  rw [sub_eq_add_neg, ← neg_one_smul K η, value,
      P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof.differentialCoeff_add,
      differentialCoeff_smul_algebraMap, evalAt_add x (isRational x) hw
        (mul_mem (x.algebraMap_mem' _) he),
      evalAt_algebraMap_mul_of_mem x (isRational x) _ he, neg_one_mul, ← sub_eq_add_neg]
  rfl

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem simpleResidue_sub (x : Place K F) {ω η : ΩF}
    (hω : -1 ≤ x.ordDifferential ω) (hη : -1 ≤ x.ordDifferential η) :
    -1 ≤ x.ordDifferential (ω - η) ∧
    simpleResidue x (ω - η) = simpleResidue x ω - simpleResidue x η := by
  rw [sub_eq_add_neg, ← neg_one_smul K η]
  have hm := neg_one_le_ordDifferential_smul x (-1 : K) hη
  refine ⟨neg_one_le_ordDifferential_add x hω hm, ?_⟩
  change resAt x _ = resAt x ω - resAt x η
  rw [resAt_add x (isRational x) hω hm, resAt_smul x (isRational x) _ hη,
    neg_one_mul, ← sub_eq_add_neg]

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem Frame.unique_normalized {r : Place K F → K} (hr : ∀ i, r (f.point i) = 0)
    {ω η : ΩF} (hω : f.Normalized r ω) (hη : f.Normalized r η) : ω = η := by
  have hreg : ω - η ∈ regularDifferentials K F := by
    refine mem_regularDifferentials_of_ord_nonneg fun x ↦ ?_
    obtain ⟨h,hs⟩ := simpleResidue_sub x (hω.1 x) (hη.1 x)
    exact regular_of_simple_zero h (by rw [hs, hω.2.1, hη.2.1, sub_self])
  let δ : Reg := ⟨ω - η,hreg⟩
  have hzero : δ = 0 := by
    apply f.eval.injective
    ext i
    rw [f.eval_apply, map_zero, Pi.zero_apply]
    change value (f.point i) (ω - η) = 0
    rw [value_sub (f.point i) (Frame.Normalized.regular f hω (hr i)) (Frame.Normalized.regular f hη (hr i)),
      hω.2.2, hη.2.2, sub_zero]
  exact sub_eq_zero.mp (congrArg Subtype.val hzero)

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem Frame.normalize {r : Place K F → K} (hr : ∀ i, r (f.point i) = 0)
    (ω : ΩF) (hω : ∀ x : Place K F, -1 ≤ x.ordDifferential ω)
    (hres : ∀ x, simpleResidue x ω = r x) :
    f.Normalized r (ω - (f.eval.symm (fun i ↦ value (f.point i) ω) : ΩF)) := by
  let c := fun i ↦ value (f.point i) ω
  let η := f.eval.symm c
  have hη (x : Place K F) : 0 ≤ x.ordDifferential (η : ΩF) :=
    ord_nonneg_of_mem x (differentialCoeff_mem η.property x)
  have he (x : Place K F) := simpleResidue_sub x (η := η) (hω x)
    (le_trans (by norm_num : (-1 : ℤ) ≤ 0) (hη x))
  refine ⟨fun x ↦ (he x).1, ?_, ?_⟩
  · intro x
    have hz : simpleResidue x η = 0 := resAt_eq_zero_of_ordDifferential_nonneg x (hη x)
    rw [(he x).2, hres, hz, sub_zero]
  · intro i
    have hw := regular_of_simple_zero (hω (f.point i)) ((hres _).trans (hr i))
    rw [value_sub _ hw (hη _), ← f.eval_apply]
    change c i - f.eval (f.eval.symm c) i = 0
    rw [f.eval.apply_symm_apply, sub_self]

end Local

include hfg in
/-- The prescribed residues determine one and only one normalized differential. -/
theorem Frame.existsUnique_normalized (D : Divisor K F) (hD0 : Divisor.degree D = 0)
    (hD : ∀ i, D (f.point i) = 0) :
    ∃! ω : ΩF, f.Normalized (fun x ↦ (D x : K)) ω := by
  have hf := hfg
  obtain ⟨x,hx,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨ω,hω,hres⟩ :=
    exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero hfg D hD0
  have hr (i : Fin n) : (D (f.point i) : K) = 0 := by rw [hD, Int.cast_zero]
  have hs := f.normalize (r := fun x ↦ (D x : K)) hr ω hω hres
  exact ⟨_, hs, fun η hη ↦ f.unique_normalized hr hη hs⟩

/-- Difference of two unit point masses, with the moving place positive. -/
def difference (o w : Place K F) : Divisor K F :=
  Finsupp.single w 1 - Finsupp.single o 1

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem degree_difference (o w : Place K F) : Divisor.degree (difference o w) = 0 := by
  simp [difference, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]

/-- The Cauchy differential with moving pole `w`, fixed pole `o`, and the
normalizations in `f`. We set it to zero on exceptional arguments. -/
def Frame.kernel (o w : Place K F) : ΩF := by
  classical
  exact if h : ∀ i, difference o w (f.point i) = 0 then
    (f.existsUnique_normalized hfg _ (degree_difference o w) h).choose else 0

theorem Frame.kernel_spec {o w : Place K F}
    (ho : ∀ i, f.point i ≠ o) (hw : ∀ i, f.point i ≠ w) :
    f.Normalized (fun x ↦ (difference o w x : K)) (f.kernel hfg o w) := by
  have h (i : Fin n) : difference o w (f.point i) = 0 := by
    simp [difference, (ho i).symm, (hw i).symm]
  rw [Frame.kernel, dite_eq_left h]
  exact (f.existsUnique_normalized hfg _ (degree_difference o w) h).choose_spec.1

theorem Frame.kernel_regular {o w : Place K F}
    (ho : ∀ i, f.point i ≠ o) (hw : ∀ i, f.point i ≠ w)
    {x : Place K F} (hxo : x ≠ o) (hxw : x ≠ w) :
    0 ≤ x.ordDifferential (f.kernel hfg o w) := by
  apply Frame.Normalized.regular f (f.kernel_spec hfg ho hw)
  simp [difference, hxo.symm, hxw.symm]

/-- Changing the normalization adds a regular differential obtained by evaluation. -/
theorem Frame.kernel_change (g : Frame K F n) {o w : Place K F}
    (ho : ∀ i, f.point i ≠ o) (hw : ∀ i, f.point i ≠ w)
    (ho' : ∀ i, g.point i ≠ o) (hw' : ∀ i, g.point i ≠ w) :
    f.kernel hfg o w = g.kernel hfg o w -
      (f.eval.symm (fun i ↦ value (f.point i) (g.kernel hfg o w)) : ΩF) := by
  obtain ⟨x,hx,hfd⟩ := ‹∃ x : F, Transcendental K x ∧
    FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F›
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hr (i : Fin n) : (difference o w (f.point i) : K) = 0 := by
    simp [difference, (ho i).symm, (hw i).symm]
  have h := g.kernel_spec hfg ho' hw'
  exact f.unique_normalized hr (f.kernel_spec hfg ho hw) (f.normalize hr _ h.1 h.2.1)

/-- The differential is additive in the signed pair of poles. -/
theorem Frame.kernel_sub {o w t : Place K F}
    (ho : ∀ i, f.point i ≠ o) (hw : ∀ i, f.point i ≠ w) (ht : ∀ i, f.point i ≠ t) :
    f.kernel hfg o w - f.kernel hfg o t = f.kernel hfg t w := by
  have hf := hfg
  obtain ⟨x,hx,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have h₁ := f.kernel_spec hfg ho hw
  have h₂ := f.kernel_spec hfg ho ht
  have h₃ := f.kernel_spec hfg ht hw
  refine f.unique_normalized ?_ ?_ h₃
  · intro i
    simp [difference, (ht i).symm, (hw i).symm]
  refine ⟨fun x ↦ (simpleResidue_sub x (h₁.1 x) (h₂.1 x)).1, ?_, ?_⟩
  · intro x
    rw [(simpleResidue_sub x (h₁.1 x) (h₂.1 x)).2, h₁.2.1, h₂.2.1]
    simp [difference]
  · intro i
    rw [value_sub _ (f.kernel_regular hfg ho hw (ho i) (hw i))
      (f.kernel_regular hfg ho ht (ho i) (ht i)), h₁.2.2, h₂.2.2, sub_zero]

#print axioms Frame.existsUnique_normalized
#print axioms Frame.kernel_spec
#print axioms Frame.kernel_regular
#print axioms Frame.kernel_change
#print axioms Frame.kernel_sub

end
end Paper60.OggPort.Cauchy
