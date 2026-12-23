import CMGeometric
import CheckGaloisHecke
import CheckConductorDescent

/-! Identification of the strong realization in Proposition 3.2 at each
good auxiliary prime with the image of the geometric non-CM operator. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "Ev" => extendedAction Δ p K
local notation "act" => intermediateJacobianAutTate N Δ p K
local notation "D" => arithmeticDiamond N Δ

open Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2

local notation "Idx" => IntermediateTateEigencharacters N Δ ∅ p K
variable (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
  IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
    Set.finite_empty a)
local notation "All" => (Σ a : Idx, Fin (P a).copies)
local notation "T" => intermediateGoodTateOperator N Δ ∅ p K
local notation "valAt" => MvPolynomial.eval₂Hom (Int.castRingHom K)

local instance : Finite Idx := finite_intermediateTateEigencharacters
local instance : Fintype Idx := Fintype.ofFinite _
local instance (i : StrongCopies P) : FiniteDimensional K (StrongSpace P i) :=
  Module.finite_of_finrank_pos (show 0 < Module.finrank K (P i.val.1).Space by
    rw [(P i.val.1).finrank_space]; decide)

variable (hp : ¬ p ∣ N) (τ : PadicAlgCl p ≃+* ℂ)
    (hP : ∀ (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j))
    (A : CMOperator Δ)

include hp hP in
theorem nonCM_value (i : All) :
    valAt i.1.val A.otherPolynomial =
      if (P i.1).HasQuadraticSelfTwist then 0 else (A.scale : K) := by
  obtain ⟨e, he, hc⟩ := exists_classicalIndex_equiv P hp τ hP
  have ev : τ.toRingHom.comp (valAt i.1.val) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (classicalIndexSystem (e i).val) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact (he i j).symm
  have lab := ((P i.1).selfTwist_iff_imaginary hp).trans (hc i)
  apply τ.injective
  change (τ.toRingHom.comp (valAt i.1.val)) A.otherPolynomial = _
  rw [ev, CMOperator.otherPolynomial, map_sub, MvPolynomial.eval₂Hom_C, A.values]
  by_cases h : (e i).val ∈ compatibleCMIndices Δ <;> simp [lab, h]

section General

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl p) (V i)]
    (v : ι → GoodHeckeGen N ∅ → PadicAlgCl p)

omit [NeZero N] in
theorem on_embedding
    (j : (∀ i, V i) →ₗ[K] W)
    (hj : ∀ m x, T m (j x) = j (fun i => v i m • x i))
    {Q : PolynomialAt N} {u : EndJ} (h : Evaluates Δ Q u)
    (x : ∀ i, V i) :
    Ev u (j x) = j (fun i => valAt (v i) Q • x i) := by
  induction h with
  | constant m =>
    rw [map_zsmul, map_one, LinearMap.smul_apply, one_apply_eq_self, ← map_zsmul]
    apply congrArg j
    funext i
    rw [Pi.smul_apply, MvPolynomial.eval₂Hom_C]
    exact (Int.cast_smul_eq_zsmul K m (x i)).symm
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂, ← map_add]
    apply congrArg j
    funext i
    rw [Pi.add_apply, map_add, add_smul]
  | step m _ ih =>
    rw [map_mul, mul_apply_eq_comp, ih]
    exact (hj m _).trans (congrArg j (funext fun i => by
      rw [map_mul, MvPolynomial.eval₂Hom_X', mul_comm, mul_smul]))

theorem range_of_values [Fintype ι] [∀ i, FiniteDimensional K (V i)]
    (j : (∀ i, V i) →ₗ[K] W) (hi : Function.Injective j)
    (hj : ∀ m x, T m (j x) = j (fun i => v i m • x i))
    (hd : ∀ i, Module.finrank K (V i) = 2)
    (hv : ∀ i, valAt (v i) A.otherPolynomial = (A.scale : K))
    (hr : Module.finrank K (LinearMap.range (Ev (complement A.scale A.op))) = 2 * Nat.card ι) :
    LinearMap.range (Ev (complement A.scale A.op)) = LinearMap.range j := by
  have hn : (A.scale : K) ≠ 0 := by exact_mod_cast A.nonzero
  let : FiniteDimensional K W := finite_arithmeticJacobianTate N Δ p K IsAlgClosed.lift
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    refine ⟨j ((A.scale : K)⁻¹ • x), ?_⟩
    rw [on_embedding v j hj A.other_evaluation]
    apply congrArg j
    funext i
    rw [hv, Pi.smul_apply, smul_inv_smul₀ hn]
  · rw [hr, ← (LinearEquiv.ofInjective j hi).finrank_eq, Module.finrank_pi_fintype]
    simp [hd, Nat.card_eq_fintype_card, mul_comm]

end General

end
end Paper60.SectionThree

