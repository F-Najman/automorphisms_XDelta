import CheckGeneralTateSplitting
import CheckTateMixedTrace
import TauCeti.LinearAlgebra.Trace.Pi

/-! # The trace of the Hecke norm on primitive coordinates

The bare operator B is the inverse diamond times the standard operator T.
The trace of TB on the actual arithmetic Tate module counts each old copy
with multiplicity two. The same computation works on the strong subspace
with any projection onto it.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct Classical

noncomputable section

section Linear

variable {k W I : Type*} [Field k] [AddCommGroup W] [Module k W] [Module.Finite k W]
  [Fintype I] {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- No invariance of the kernel of E is required. -/
theorem rankTwo_trace_projected (j : (∀ i, V i) →ₗ[k] W) (hj : Function.Injective j)
    (hd : ∀ i, Module.finrank k (V i) = 2) (A E : Module.End k W)
    (hE : ∀ x, E x ∈ LinearMap.range j) (hf : ∀ x ∈ LinearMap.range j, E x = x)
    (w : I → k) (hw : ∀ x, A (j x) = j (fun i => w i • x i)) :
    LinearMap.trace k W (A * E) = 2 * ∑ i, w i := by
  let : ∀ i, Module.Finite k (V i) :=
    fun i => Module.finite_of_finrank_pos (by rw [hd]; decide)
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hrj (x) : r (j x) = x := LinearMap.congr_fun hr x
  let q := r.comp E
  have he : A * E = (A.comp j).comp q := by
    refine LinearMap.ext fun x => ?_
    change A (E x) = A (j (r (E x)))
    obtain ⟨y, hy⟩ := hE x
    rw [← hy, hrj]
  have hq : q.comp (A.comp j) = LinearMap.piMap (fun i => w i • (LinearMap.id : V i →ₗ[k] V i)) := by
    refine LinearMap.ext fun x => ?_
    change r (E (A (j x))) = _
    rw [hw, hf _ ⟨_, rfl⟩, hrj]
    rfl
  rw [he, LinearMap.trace_comp_comm', hq, LinearMap.trace_piMap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, LinearMap.trace_id, hd, smul_eq_mul, mul_comm, Nat.cast_ofNat]

end Linear

local notation "ℚbar" => AlgebraicClosure ℚ
variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}
variable (P : (a : IntermediateTateEigencharacters M H S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "J" => (Σ a : I, Fin (P a).copies)
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH M H)
local notation "op" => intermediateGoodTateOperator M H S p k

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ M) (ho : ℓ ∉ S)
local notation "T" => intermediateHeckeTate M H p k ⟨ℓ, Fact.out⟩
local notation "d" => (primeDiamond hg)⁻¹
local notation "B" => intermediateJacobianAutTate M H p k (arithmeticDiamond M H (primeDiamond hg)) * T
local notation "t" => (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩ : GoodHeckeGen M S)

def packetNorm (a : I) : k := a.val t ^ 2 * a.val (.inr d)

omit [CharZero k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [IsAlgClosed k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] in
theorem packet_trace_projected {L : Type*} [Fintype L]
    {V : L → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (j : (∀ i, V i) →ₗ[k] W) (hj : Function.Injective j)
    (hd : ∀ i, Module.finrank k (V i) = 2) (E : Module.End k W)
    (hE : ∀ x, E x ∈ LinearMap.range j) (hf : ∀ x ∈ LinearMap.range j, E x = x)
    (a : L → I) (hw : ∀ m x, op m (j x) = j (fun i => (a i).val m • x i)) :
    LinearMap.trace k W (T * B * E) = 2 * ∑ i, packetNorm ℓ hg ho (a i) := by
  let : Module.Finite k W := finite_arithmeticJacobianTate M H p k IsAlgClosed.lift
  apply rankTwo_trace_projected j hj hd _ E hE hf
  intro x
  rw [act_diamond]
  change op t (op (.inr d) (op t (j x))) = _
  rw [hw, hw, hw]
  apply congrArg j
  funext i
  simp only [packetNorm, smul_smul, pow_two]
  rw [mul_comm ((a i).val (.inr d)), mul_assoc]

local instance : Finite I := finite_intermediateTateEigencharacters
local instance : Fintype I := Fintype.ofFinite _

variable (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)

include hc hi in
theorem heckeNorm_trace_all :
    LinearMap.trace k W (T * B) = 2 * ∑ i : J, packetNorm ℓ hg ho i.1 := by
  obtain ⟨e, _, ht⟩ := primitiveCoordinates_of_irreducible P hc hi
  rw [← mul_one (T * B)]
  refine packet_trace_projected ℓ hg ho e.symm.toLinearMap e.symm.injective
    (fun i => (P i.1).finrank_space) 1 (fun x => ⟨e x, e.symm_apply_apply x⟩)
    (fun _ _ => rfl) (fun i => i.1) ?_
  intro m x
  apply e.injective
  change e (op m (e.symm x)) = e (e.symm _)
  rw [e.apply_symm_apply]
  funext i
  rw [ht, e.apply_symm_apply]

include hc hi in
theorem heckeNorm_trace_strong (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) :
    ∃ R : PrimitiveJacobianRealization M H p k κ (StrongCopies P) (StrongSpace P)
        (SelfTwistCopies P × Fin 2),
      Function.Surjective R.cmProjection ∧
      ∀ E : Module.End k W, (∀ x, E x ∈ LinearMap.range R.embedding) →
        (∀ x ∈ LinearMap.range R.embedding, E x = x) →
        LinearMap.trace k W (T * B * E) =
          2 * ∑ i : StrongCopies P, packetNorm ℓ hg ho i.val.1 := by
  obtain ⟨R, hR, _, hT⟩ := exists_heckePrimitiveJacobianRealization P hc hi κ
  exact ⟨R, hR, fun E hE hf => packet_trace_projected ℓ hg ho R.embedding
    R.embedding_injective R.dimension_two E hE hf (fun i => i.val.1) hT⟩

#print axioms rankTwo_trace_projected
#print axioms packet_trace_projected
#print axioms heckeNorm_trace_all
#print axioms heckeNorm_trace_strong

end
end Paper60.OggPort
