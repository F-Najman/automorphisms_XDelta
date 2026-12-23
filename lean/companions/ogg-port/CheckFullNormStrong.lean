import CheckFullNormPacket

/-! # The norm difference in Proposition 4.1(b)

The two sums use ordinary complex absolute values under the same embedding.
They are indexed by the strong and self-twisted copies respectively. This
does not identify every quadratic self-twist with an imaginary one.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct Classical

noncomputable section

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}
variable (P : (a : IntermediateTateEigencharacters M H S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "J" => (Σ a : I, Fin (P a).copies)
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH M H)

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ M) (ho : ℓ ∉ S) (τ : k →+* ℂ)
local notation "T" => intermediateHeckeTate M H p k ⟨ℓ, Fact.out⟩
local notation "B" => intermediateJacobianAutTate M H p k (arithmeticDiamond M H (primeDiamond hg)) * T
local notation "t" => (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩ : GoodHeckeGen M S)

local instance : Finite I := finite_intermediateTateEigencharacters
local instance : Fintype I := Fintype.ofFinite _

omit [CharZero k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [IsAlgClosed k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] in
private theorem re_norm_sum {L : Type*} [Fintype L] (a : L → I) :
    (τ (2 * ∑ i, packetNorm ℓ hg ho (a i))).re = 2 * ∑ i, ‖τ ((a i).val t)‖ ^ 2 := by
  simp only [map_mul, map_sum, map_ofNat, packetNorm_eq_norm_sq, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum, Complex.ofReal_re]

variable (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
    {κ : CyclotomicField M ℚ →ₐ[ℚ] AlgebraicClosure ℚ}
    (R : PrimitiveJacobianRealization M H p k κ (StrongCopies P) (StrongSpace P)
      (SelfTwistCopies P × Fin 2))
    (hT : ∀ m x, intermediateGoodTateOperator M H S p k m (R.embedding x) =
      R.embedding (fun i => i.val.1.val m • x i))
    (E : Module.End k (k ⊗[ℤ_[p]] TateModule p (JH M H)))
    (hE : ∀ x, E x ∈ LinearMap.range R.embedding)
    (hf : ∀ x ∈ LinearMap.range R.embedding, E x = x)

omit [IsAlgClosed k] [T2Space k] [IsTopologicalRing k] in
include hT hE hf in
theorem heckeNorm_trace_strong_eq_sum_norm_sq :
    (τ (LinearMap.trace k W (T * B * E))).re =
      2 * ∑ i : StrongCopies P, ‖τ (i.val.1.val t)‖ ^ 2 := by
  rw [packet_trace_projected ℓ hg ho R.embedding R.embedding_injective R.dimension_two E hE hf
    (fun i => i.val.1) hT]
  exact re_norm_sum ℓ hg ho τ (fun i : StrongCopies P => i.val.1)

include hc hi hT hE hf in
/-- The arithmetic expression on the right of the strict inequality in
`analyticAut_modular_of_tate_trace_difference`, with any projection onto
the given strong subspace. -/
theorem heckeNorm_trace_difference_eq_sum_norm_sq :
    2 * (τ (LinearMap.trace k W (T * B * E))).re - (τ (LinearMap.trace k W (T * B))).re =
      2 * ((∑ i : StrongCopies P, ‖τ (i.val.1.val t)‖ ^ 2) -
           (∑ i : SelfTwistCopies P, ‖τ (i.val.1.val t)‖ ^ 2)) := by
  have hall : (τ (LinearMap.trace k W (T * B))).re = 2 * ∑ i : J, ‖τ (i.1.val t)‖ ^ 2 := by
    rw [heckeNorm_trace_all P ℓ hg ho hc hi]
    exact re_norm_sum ℓ hg ho τ (fun i : J => i.1)
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : J => (P i.1).HasQuadraticSelfTwist) (fun i => ‖τ (i.1.val t)‖ ^ 2)
  rw [heckeNorm_trace_strong_eq_sum_norm_sq P ℓ hg ho τ R hT E hE hf, hall, ← hsplit]
  ring

#print axioms heckeNorm_trace_strong_eq_sum_norm_sq
#print axioms heckeNorm_trace_difference_eq_sum_norm_sq

end
end Paper60.OggPort
