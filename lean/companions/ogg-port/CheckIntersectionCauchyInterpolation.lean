import CheckIntersectionCauchyKernel

/-! # Finite interpolation of a normalized Cauchy differential

For a degree-d function with simple poles Pᵢ and simple zeros Qⱼ, multiplication by
the function takes the normalized differentials at the Qⱼ to linear combinations
of those at the Pᵢ. Evaluation on the Qⱼ determines the coefficients.
-/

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

include hfg in
/-- A differential with at most one simple pole is regular, by Riemann–Roch. -/
theorem regular_of_one_simple_pole (o : Place K F) {ω : ΩF}
    (ho : -1 ≤ o.ordDifferential ω)
    (hreg : ∀ x : Place K F, x ≠ o → 0 ≤ x.ordDifferential ω) :
    ω ∈ regularDifferentials K F := by
  classical
  by_cases hω : ω = 0
  · rw [hω]
    exact Submodule.zero_mem _
  obtain ⟨x,hx,hfd⟩ := hfg
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have hRR : FunctionFieldRiemannRoch K F :=
    functionFieldRiemannRoch_of_isAlgClosed_of_transcendental hx hfd
  let D := canonicalDivisorOf hω
  let P : Divisor K F := Finsupp.single o 1
  have hm : (1 : F) ∈ LSpace (D + P) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v ↦ ?_)
    rw [v.ord_one, Finsupp.add_apply, show D v = v.ordDifferential ω by
      exact canonicalDivisorOf_apply hω v]
    by_cases hv : v = o
    · subst v
      rw [show P o = 1 from Finsupp.single_eq_same]
      omega
    · rw [show P v = 0 from Finsupp.single_eq_of_ne hv]
      have := hreg v hv
      omega
  have hd :=
    P2MW.S_AlgebraicCurve_exists_ordDifferential_eq_neg_one_of_ne.AlgebraicCurve.ThirdKind.degree_nonneg_of_mem_lSpace
      hm one_ne_zero
  have hdegP : Divisor.degree P = 1 := by
    simp [P,Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
  have hel : ell (-P) = 0 :=
    P2MW.S_AlgebraicCurve_exists_ordDifferential_eq_neg_one_of_ne.AlgebraicCurve.ThirdKind.ell_eq_zero_of_degree_neg
      (by rw [map_neg, hdegP]; norm_num)
  have rP := hRR hω (D+P)
  have rD := hRR hω D
  rw [show canonicalDivisorOf hω - (D+P) = -P by dsimp [D]; abel, hel, map_add, hdegP] at rP
  rw [show canonicalDivisorOf hω - D = 0 from sub_self D, ell_zero_eq_one hRR] at rD
  rw [map_add, hdegP] at hd
  have hg : ell D = genus K F := (ell_canonicalDivisorOf_eq hω).trans
    (finite_and_finrank_regularDifferentials_eq_genus (K := K) (F := F)).2
  push_cast at rP rD
  have hpos : 0 < ell (D+P) := by omega
  let : Module.Finite K ↥(LSpace (D + P)) := Module.finite_of_finrank_pos hpos
  have hp : 0 ≤ P := fun v ↦ by
    dsimp [P]
    rw [Finsupp.single_apply]
    split <;> simp
  have heq : LSpace D = LSpace (D+P) :=
    Submodule.eq_of_le_of_finrank_le (lSpace_mono (le_add_of_nonneg_right hp))
      (show ell (D+P) ≤ ell D by omega)
  rw [← heq] at hm
  refine mem_regularDifferentials_of_ord_nonneg fun v ↦ ?_
  have h := (mem_lSpace_iff_ord.mp hm).resolve_left one_ne_zero v
  rw [v.ord_one, show D v = v.ordDifferential ω by exact canonicalDivisorOf_apply hω v] at h
  exact neg_nonpos.mp h

section Local

variable [∀ v : Place K F, v.DCoordGenerates]

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem value_lincomb {ι : Type} (x : Place K F) (s : Finset ι) (c : ι → K) (ω : ι → ΩF)
    (h : ∀ i, 0 ≤ x.ordDifferential (ω i)) :
    0 ≤ x.ordDifferential (∑ i ∈ s, c i • ω i) ∧
    value x (∑ i ∈ s, c i • ω i) = ∑ i ∈ s, c i * value x (ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ordDifferential_zero, value, x.differentialCoeff_zero]
    have hz := evalAt_add x (isRational x)
      (zero_mem x.toValuationSubring) (zero_mem x.toValuationSubring)
    rw [zero_add] at hz
    exact ⟨le_rfl, (left_eq_add.mp hz)⟩
  | @insert i s hi ih =>
    have hw := mem_of_ord_nonneg x (f := x.differentialCoeff (ω i)) (h i)
    have hs := mem_of_ord_nonneg x (f := x.differentialCoeff (∑ j ∈ s, c j • ω j)) ih.1
    have hc := mul_mem (x.algebraMap_mem' (c i)) hw
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    unfold value at *
    unfold Place.ordDifferential
    rw [P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof.differentialCoeff_add,
        differentialCoeff_smul_algebraMap, evalAt_add x (isRational x) hc hs,
        evalAt_algebraMap_mul_of_mem x (isRational x) _ hw, ih.2]
    exact ⟨ord_nonneg_of_mem x (add_mem hc hs), rfl⟩

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem simpleResidue_lincomb {ι : Type} (x : Place K F) (s : Finset ι) (c : ι → K) (ω : ι → ΩF)
    (h : ∀ i, -1 ≤ x.ordDifferential (ω i)) :
    -1 ≤ x.ordDifferential (∑ i ∈ s, c i • ω i) ∧
    simpleResidue x (∑ i ∈ s, c i • ω i) = ∑ i ∈ s, c i * simpleResidue x (ω i) := by
  classical
  change _ ∧ resAt x _ = ∑ i ∈ s, c i * resAt x (ω i)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ordDifferential_zero]
    exact ⟨by norm_num, resAt_eq_zero_of_ordDifferential_nonneg x
      (by rw [ordDifferential_zero])⟩
  | @insert i s hi ih =>
    have hi' := neg_one_le_ordDifferential_smul x (c i) (h i)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, resAt_add x (isRational x) hi' ih.1,
        resAt_smul x (isRational x) _ (h i), ih.2]
    exact ⟨neg_one_le_ordDifferential_add x hi' ih.1, rfl⟩

variable {d : ℕ}

/-- A normalized differential with simple poles supported on a fixed list and
the base point is the sum of the corresponding normalized Cauchy differentials. -/
theorem Frame.expand {o : Place K F} (ho : ∀ i, f.point i ≠ o)
    (P : Fin d → Place K F) (hp : Function.Injective P)
    (hP : ∀ i j, f.point j ≠ P i)
    {ω : ΩF} (hsimple : ∀ x : Place K F, -1 ≤ x.ordDifferential ω)
    (hreg : ∀ x : Place K F, x ≠ o → (∀ i, x ≠ P i) → 0 ≤ x.ordDifferential ω)
    (heval : ∀ i, value (f.point i) ω = 0) :
    ω = ∑ i, simpleResidue (P i) ω • f.kernel hfg o (P i) := by
  classical
  let c := fun i ↦ simpleResidue (P i) ω
  let κ := fun i ↦ f.kernel hfg o (P i)
  let η := ∑ i, c i • κ i
  have hk (i : Fin d) : f.Normalized (fun x ↦ (difference o (P i) x : K)) (κ i) :=
    f.kernel_spec hfg ho (hP i)
  have he (x : Place K F) := simpleResidue_lincomb x Finset.univ c κ (fun i ↦ (hk i).1 x)
  have hs (x : Place K F) := simpleResidue_sub x (η := η) (hsimple x) (he x).1
  have hres (x : Place K F) (hx : x ≠ o) : simpleResidue x η = simpleResidue x ω := by
    rw [(he x).2]
    by_cases h : ∃ i, P i = x
    · obtain ⟨i,rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simp [(hk i).2.1, difference, hx.symm, c]
      · intro j _ hji
        simp [(hk j).2.1, difference, hx.symm, hp.ne hji]
      · simp
    · have h' (i : Fin d) : P i ≠ x := fun hi ↦ h ⟨i,hi⟩
      have hz : simpleResidue x ω = 0 := resAt_eq_zero_of_ordDifferential_nonneg x
        (hreg x hx (fun i ↦ (h' i).symm))
      rw [hz]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [(hk i).2.1, difference, hx.symm, h' i]
  have hmem : ω - η ∈ regularDifferentials K F := by
    refine regular_of_one_simple_pole hfg o (hs o).1 fun x hx ↦ ?_
    exact regular_of_simple_zero (hs x).1 (by rw [(hs x).2, hres x hx, sub_self])
  let δ : Reg := ⟨ω - η,hmem⟩
  have hzero : δ = 0 := by
    apply f.eval.injective
    ext j
    rw [f.eval_apply, map_zero, Pi.zero_apply]
    change value (f.point j) (ω - η) = 0
    have hv := value_lincomb (f.point j) Finset.univ c κ (fun i ↦
      f.kernel_regular hfg ho (hP i) (ho j) (hP i j))
    rw [value_sub _ (hreg _ (ho j) (fun i ↦ hP i j)) hv.1, heval, hv.2,
        Finset.sum_eq_zero (fun i _ ↦ by rw [(hk i).2.2, mul_zero]), sub_zero]
  exact sub_eq_zero.mp (congrArg Subtype.val hzero)

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem value_smul_of_simple_zero (x : Place K F) {h : F} (hh : h ≠ 0)
    (hx : x.ord h = 1) {ω : ΩF} (hω : -1 ≤ x.ordDifferential ω) :
    x.evalAt (h / x.dCoordFn) ≠ 0 ∧
    value x (h • ω) = x.evalAt (h / x.dCoordFn) * simpleResidue x ω := by
  have ht := dCoordFn_ne_zero x
  have hq : x.ord (h / x.dCoordFn) = 0 := by
    rw [div_eq_mul_inv, x.ord_mul hh (inv_ne_zero ht), hx, x.ord_inv, x.ord_dCoordFn]
    norm_num
  have hv := mem_of_ord_nonneg x (f := h / x.dCoordFn) (le_of_eq hq.symm)
  have hr := (neg_one_le_ordDifferential_iff x ω).mp hω
  refine ⟨x.evalAt_ne_zero_of_ord_eq_zero (isRational x) (div_ne_zero hh ht) hq, ?_⟩
  change _ = _ * x.evalAt (resFn x ω)
  rw [← x.evalAt_mul_of_mem (isRational x) hv hr, value, x.differentialCoeff_smul,
      resFn, ← mul_assoc, div_mul_cancel₀ _ ht]

end Local

variable {d : ℕ} {o : Place K F} {P Q : Fin d → Place K F} {h : F}

/-- Two disjoint simple fibers of a function, with the pole fiber exhaustive.
The base point and the normalization places are disjoint from both. -/
structure SimpleFibers (o : Place K F) (P Q : Fin d → Place K F) (h : F) : Prop where
  base : ∀ i, f.point i ≠ o
  pole : ∀ i j, f.point j ≠ P i
  zero : ∀ i j, f.point j ≠ Q i
  pole_ne : ∀ i, P i ≠ o
  zero_ne : ∀ i, Q i ≠ o
  pole_inj : Function.Injective P
  zero_inj : Function.Injective Q
  ne_zero : h ≠ 0
  ord_pole : ∀ i, (P i).ord h = -1
  ord_zero : ∀ i, (Q i).ord h = 1
  regular : ∀ x : Place K F, (∀ i, x ≠ P i) → 0 ≤ x.ord h

omit [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] in
theorem SimpleFibers.disjoint {f : Frame K F n} (s : SimpleFibers f o P Q h)
    (j i : Fin d) : Q j ≠ P i := by
  intro he
  have hh := s.ord_zero j
  rw [he, s.ord_pole] at hh
  norm_num at hh

/-- The matrix of values of fixed kernels at the moving zeros. -/
def Frame.cauchyMatrix (o : Place K F) (P Q : Fin d → Place K F) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun j i ↦ value (Q j) (f.kernel hfg o (P i))

/-- The residues of the products at the fixed poles. -/
def Frame.residueMatrix (o : Place K F) (P Q : Fin d → Place K F) (h : F) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ simpleResidue (P i) (h • f.kernel hfg o (Q j))

theorem Frame.expand_smul_kernel (s : SimpleFibers f o P Q h) (j : Fin d) :
    h • f.kernel hfg o (Q j) =
      ∑ i, f.residueMatrix hfg o P Q h i j • f.kernel hfg o (P i) := by
  have hf := hfg
  obtain ⟨x,hx,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let ω := f.kernel hfg o (Q j)
  have hk := f.kernel_spec hfg s.base (s.zero j)
  have hw : ω ≠ 0 := by
    intro he
    have hz : simpleResidue (Q j) ω = 0 := resAt_eq_zero_of_ordDifferential_nonneg (Q j)
      (by rw [he, ordDifferential_zero])
    rw [hk.2.1] at hz
    simp [difference, (s.zero_ne j).symm] at hz
  have hmul (v : Place K F) : v.ordDifferential (h • ω) = v.ord h + v.ordDifferential ω :=
    v.ordDifferential_smul s.ne_zero (differentialCoeff_ne_zero v hw)
  refine f.expand hfg s.base P s.pole_inj s.pole (ω := h • ω) ?_ ?_ ?_
  · intro v
    rw [hmul]
    by_cases hmem : ∃ i, P i = v
    · obtain ⟨i,rfl⟩ := hmem
      rw [s.ord_pole]
      exact le_add_of_nonneg_right
        (f.kernel_regular hfg s.base (s.zero j) (s.pole_ne i) (s.disjoint j i).symm)
    · exact le_add_of_nonneg_of_le (s.regular v (fun i he ↦ hmem ⟨i,he.symm⟩)) (hk.1 v)
  · intro v ho hp
    rw [hmul]
    by_cases hv : v = Q j
    · subst v
      rw [s.ord_zero, add_comm]
      exact neg_le_iff_add_nonneg.mp (hk.1 _)
    · exact add_nonneg (s.regular v hp) (f.kernel_regular hfg s.base (s.zero j) ho hv)
  · intro i
    let v := f.point i
    have hh := mem_of_ord_nonneg v (s.regular v (fun k ↦ s.pole k i))
    have hw := mem_of_ord_nonneg v (f := v.differentialCoeff ω)
      (f.kernel_regular hfg s.base (s.zero j) (s.base i) (s.zero j i))
    rw [value, v.differentialCoeff_smul, v.evalAt_mul_of_mem (isRational v) hh hw]
    change _ * value (f.point i) ω = 0
    rw [hk.2.2, mul_zero]

/-- Evaluation gives a diagonal product, including all leading coefficients. -/
theorem Frame.cauchyMatrix_mul (s : SimpleFibers f o P Q h) :
    f.cauchyMatrix hfg o P Q * f.residueMatrix hfg o P Q h =
      Matrix.diagonal (fun j ↦ (Q j).evalAt (h / (Q j).dCoordFn)) := by
  have hf := hfg
  obtain ⟨x,hx,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  ext l j
  have hk := f.kernel_spec hfg s.base (s.zero j)
  have hv := (value_smul_of_simple_zero (Q l) s.ne_zero (s.ord_zero l) (hk.1 _)).2
  rw [hk.2.1, f.expand_smul_kernel hfg s j,
      (value_lincomb (Q l) Finset.univ (fun i ↦ f.residueMatrix hfg o P Q h i j)
        (fun i ↦ f.kernel hfg o (P i))
        (fun i ↦ f.kernel_regular hfg s.base (s.pole i) (s.zero_ne l) (s.disjoint l i))).2] at hv
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  convert hv using 1
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · by_cases he : l = j
    · subst j
      simp [difference, (s.zero_ne l).symm]
    · simp [difference, (s.zero_ne l).symm, he, s.zero_inj.ne (Ne.symm he)]

theorem Frame.cauchyMatrix_isUnit_det (s : SimpleFibers f o P Q h) :
    IsUnit (f.cauchyMatrix hfg o P Q).det := by
  have hf := hfg
  obtain ⟨x,hx,hfd⟩ := hf
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hd := congrArg Matrix.det (f.cauchyMatrix_mul hfg s)
  rw [Matrix.det_mul, Matrix.det_diagonal] at hd
  refine isUnit_iff_ne_zero.mpr fun hz ↦ ?_
  rw [hz, zero_mul] at hd
  apply (Finset.prod_ne_zero_iff.mpr ?_) hd.symm
  intro i _
  exact (value_smul_of_simple_zero (Q i) s.ne_zero (s.ord_zero i)
    ((f.kernel_spec hfg s.base (s.zero i)).1 _)).1

/-- Finite interpolation of a moving Cauchy differential by fixed ones. -/
theorem Frame.interpolate_kernel (s : SimpleFibers f o P Q h) (j : Fin d) :
    h • f.kernel hfg o (Q j) =
      ∑ i, ((f.cauchyMatrix hfg o P Q)⁻¹ i j * (Q j).evalAt (h / (Q j).dCoordFn)) •
        f.kernel hfg o (P i) := by
  have hm := congrArg (fun M ↦ (f.cauchyMatrix hfg o P Q)⁻¹ * M) (f.cauchyMatrix_mul hfg s)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (f.cauchyMatrix_isUnit_det hfg s),
      Matrix.one_mul] at hm
  rw [f.expand_smul_kernel hfg s j, hm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal]

#print axioms regular_of_one_simple_pole
#print axioms Frame.expand
#print axioms Frame.cauchyMatrix_mul
#print axioms Frame.cauchyMatrix_isUnit_det
#print axioms Frame.interpolate_kernel

end
end Paper60.OggPort.Cauchy
