import Theorems.Thm_AlgebraicCurve_exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero
import Theorems.Thm_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff
import Theorems.Thm_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus

/-! # Normalized differentials of the third kind

On an algebraically closed characteristic-zero curve field choose g evaluation
places off an arbitrary finite set. Every degree-zero divisor disjoint from
these places determines a unique differential with at most simple poles,
the prescribed residues, and zero coefficients at the evaluation places.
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


/-- The coefficient of a regular differential in the chosen uniformizer. -/
def value (x : Place K F) (ω : ΩF) : K := x.evalAt (x.differentialCoeff ω)

/-- The residue of a differential with at most a simple pole. -/
def simpleResidue (x : Place K F) (ω : ΩF) : K :=
  x.evalAt (x.dCoordFn * x.differentialCoeff ω)

/-- Evaluation places with an invertible evaluation map. -/
structure Frame (K F : Type) [Field K] [Field F] [Algebra K F] (n : ℕ) where
  point : Fin n → Place K F
  injective : Function.Injective point
  eval : ↥(regularDifferentials K F) ≃ₗ[K] (Fin n → K)
  eval_apply : ∀ (ω : ↥(regularDifferentials K F)) (i : Fin n), eval ω i = value (point i) ω

variable (hfg : ∃ x : F, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)

include hfg in
/-- The normalization places can be chosen away from any finite exceptional set. -/
theorem exists_frame_avoiding (s : Finset (Place K F)) :
    ∃ f : Frame K F (genus K F), ∀ i, f.point i ∉ s := by
  classical
  obtain ⟨x, hx, hfd⟩ := hfg
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hRR : FunctionFieldRiemannRoch K F := functionFieldRiemannRoch_of_isAlgClosed_of_transcendental hx hfd
  let : Infinite (Place K F) := infinite_place (ell_zero_eq_one hRR) hx
  obtain ⟨hfin, hdim⟩ := finite_and_finrank_regularDifferentials_eq_genus (K := K) (F := F)
  let e : {v : Place K F // v ∉ s} → Module.Dual K Reg := fun v ↦ evalFunctional v.1
  have hspan : Submodule.span K (Set.range e) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hlt)
    let θ : Reg := (Module.evalEquiv K Reg).symm φ
    have hθ : (θ : ΩF) ≠ 0 := by
      intro hz
      have h : θ = 0 := Subtype.ext hz
      exact hφ0 ((Module.evalEquiv K Reg).apply_symm_apply φ ▸
        (show Module.evalEquiv K Reg θ = 0 by rw [h, map_zero]))
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (s ∪ (canonicalDivisorOf hθ).support)
    rw [Finset.mem_union, not_or] at hv
    have h1 : e ⟨v,hv.1⟩ ∈ LinearMap.ker φ := hker (Submodule.subset_span ⟨_, rfl⟩)
    have h2 : evalFunctional v θ = 0 := by
      change evalFunctional v ((Module.evalEquiv K Reg).symm φ) = 0
      rw [Module.apply_evalEquiv_symm_apply]
      exact h1
    apply hv.2
    rw [Finsupp.mem_support_iff, canonicalDivisorOf_apply]
    exact (ord_pos_of_evalAt_eq_zero v (isRational v) (differentialCoeff_ne_zero v hθ)
      (differentialCoeff_mem θ.property v) h2).ne'
  obtain ⟨t, ht, htspan, hli⟩ := exists_linearIndependent K (Set.range e)
  rw [hspan] at htspan
  let b₀ : Module.Basis t K (Module.Dual K Reg) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, htspan])
  let σ := b₀.indexEquiv (Module.finBasisOfFinrankEq K Reg hdim).dualBasis
  let b := b₀.reindex σ
  have hb (i : Fin (genus K F)) : b i ∈ Set.range e := by
    rw [show b = b₀.reindex σ from rfl, Module.Basis.reindex_apply,
      show b₀ = Module.Basis.mk hli (by rw [Subtype.range_coe, htspan]) from rfl, Module.Basis.mk_apply]
    exact ht (σ.symm i).2
  choose v hv using hb
  refine ⟨⟨fun i ↦ (v i).1, ?_, (Module.evalEquiv K Reg).trans b.dualBasis.equivFun,
    ?_⟩, fun i ↦ (v i).2⟩
  · intro i j h
    apply b.injective
    rw [← hv, ← hv]
    exact congrArg e (Subtype.ext h)
  · intro ω i
    rw [LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr, ← hv]
    rfl

variable {n : ℕ} (f : Frame K F n)

/-- The basis dual to the selected evaluations. -/
def Frame.basis : Module.Basis (Fin n) K Reg :=
  (Pi.basisFun K (Fin n)).map f.eval.symm

omit [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] in
@[simp] theorem Frame.basis_repr (ω : Reg) (i : Fin n) :
    f.basis.repr ω i = value (f.point i) ω := by
  rw [← f.eval_apply]
  simp [Frame.basis]

omit [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] in
theorem Frame.value_basis (i j : Fin n) :
    value (f.point j) (f.basis i) = if i = j then 1 else 0 := by
  rw [← f.eval_apply]
  simp [Frame.basis, Pi.single_apply, eq_comm]

/-- At most simple poles with a prescribed residue function and zero evaluation
at all normalization places. -/
def Frame.Normalized (r : Place K F → K) (ω : ΩF) : Prop :=
  (∀ x : Place K F, -1 ≤ x.ordDifferential ω) ∧
  (∀ x, simpleResidue x ω = r x) ∧
  ∀ i, value (f.point i) ω = 0

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem regular_of_simple_zero {x : Place K F} {ω : ΩF} (h : -1 ≤ x.ordDifferential ω)
    (hz : simpleResidue x ω = 0) : 0 ≤ x.ordDifferential ω := by
  have hne : x.ordDifferential ω ≠ -1 := fun he ↦
    resAt_ne_zero_of_ordDifferential_eq_neg_one x (isRational_of_isCurveOver x) he hz
  omega

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
theorem Frame.Normalized.regular {r : Place K F → K} {ω : ΩF}
    (hω : f.Normalized r ω) {x : Place K F} (hx : r x = 0) :
    0 ≤ x.ordDifferential ω :=
  regular_of_simple_zero (hω.1 x) ((hω.2.1 x).trans hx)

#print axioms exists_frame_avoiding
#print axioms Frame.basis_repr
#print axioms Frame.value_basis

end
end Paper60.OggPort.Cauchy
