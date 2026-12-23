import CheckGeneralTateCoordinates
import CheckGaloisSquares

/-! # The potentially abelian quotient of the actual intermediate Tate module

Each occurrence of a primitive packet with a continuous quadratic self-twist
contributes two character coordinates. The complementary copies are
irreducible on every open subgroup. This constructs the projection and
its kernel on one and the same arithmetic Jacobian, with all old copies.
The predicate is intrinsic to the Galois representation. Identification
with a classical CM count is a separate comparison. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}

local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH M H)
local notation "ρ" => intermediateTateRepresentation M H p k
variable (P : (a : IntermediateTateEigencharacters M H S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
local notation "J" => (Σ a : I, Fin (P a).copies)

/-- Index the individual copies, so that a lower-level form is counted once
for each divisor of the level ratio. -/
abbrev SelfTwistCopies := {i : J // (P i.1).HasQuadraticSelfTwist}
abbrev StrongCopies := {i : J // ¬ (P i.1).HasQuadraticSelfTwist}
abbrev StrongSpace (i : StrongCopies P) := ↥(P i.val.1).Space

omit [CharZero k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] [IsAlgClosed k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] in
/-- This finiteness is independent of the chosen classical witnesses. -/
theorem finite_intermediateTateEigencharacters : Finite I := by
  classical
  let : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let : Fintype I := (heckeEigenspace_iSupIndep T (fun a : GoodHeckeGen M S → k => a)
    Function.injective_id).fintypeNeBotOfFiniteDimensional
  infer_instance

/-- Split the actual Tate module into the strongly irreducible part and a
surjective character quotient. Record the representation on each surviving
copy for subsequent twist-conductor comparisons. -/
theorem exists_heckePrimitiveJacobianRealization
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) :
    ∃ R : PrimitiveJacobianRealization M H p k κ (StrongCopies P) (StrongSpace P)
        (SelfTwistCopies P × Fin 2),
      Function.Surjective R.cmProjection ∧
      (∀ i, R.representations i = (P i.val.1).rep) ∧
      ∀ m x, T m (R.embedding x) = R.embedding (fun i => i.val.1.val m • x i) := by
  classical
  let : Finite I := finite_intermediateTateEigencharacters
  obtain ⟨e, he, ht⟩ := primitiveCoordinates_of_irreducible P hc hi
  let V := fun i : J => ↥(P i.1).Space
  let U := (∀ i : StrongCopies P, V i.val)
  let B := (∀ i : SelfTwistCopies P, V i.val)
  let split : W ≃ₗ[k] U × B :=
    (e.trans (LinearEquiv.piEquivPiSubtypeProd k (fun i : J => (P i.1).HasQuadraticSelfTwist) V)).trans
      (LinearEquiv.prodComm k B U)
  let σ : ∀ i : SelfTwistCopies P, Representation k Gal (V i.val) := fun i => (P i.val.1).rep
  have hσ (s : Gal) (x : W) (i : SelfTwistCopies P) :
      (split (ρ s x)).2 i = σ i s ((split x).2 i) := he s x i.val
  choose χ hχ hn h₂ htw using (fun i : SelfTwistCopies P => i.property)
  obtain ⟨proj, hsurj, hker, hchars⟩ :=
    exists_cmProjection_and_characters_of_quadraticSelfTwists ρ split σ hσ
      (fun i => (P i.val.1).finrank_space) χ (fun i => Units.continuous_val.comp (hχ i)) hn h₂ htw
  let j := split.symm.toLinearMap.comp (LinearMap.inl k U B)
  have jj (x : U) : split (j x) = (x, 0) := split.apply_symm_apply _
  have hj (m : GoodHeckeGen M S) (x : U) :
      T m (j x) = j (fun i => i.val.1.val m • x i) := by
    apply split.injective
    rw [jj]
    apply Prod.ext
    · funext i
      change e (T m (j x)) i.val = i.val.1.val m • (x i : (P i.val.1).Space)
      rw [ht]
      exact congrArg (fun y : (P i.val.1).Space => i.val.1.val m • y)
        (congrFun (congrArg Prod.fst (jj x)) i)
    · funext i
      change e (T m (j x)) i.val = 0
      rw [ht, show e (j x) i.val = 0 from congrFun (congrArg Prod.snd (jj x)) i, smul_zero]
  refine ⟨{
    representations := fun i => (P i.val.1).rep
    dimension_two := fun i => (P i.val.1).finrank_space
    irreducible_restriction := fun L i => (P i.val.1).irreducibleOnOpen hc (hi _) i.property
      L.toIntermediateField.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen _)
    commonDeterminantFactor := fun s =>
      Units.map (algebraMap ℤ_[p] k).toMonoidHom (cyclotomicCharacter ℚbar p s.toRingEquiv)
    diamondEigenvalue := fun i d => i.val.1.val (.inr d⁻¹)
    determinant := ?_
    embedding := j
    embedding_injective := split.symm.injective.comp LinearMap.inl_injective
    map_galois := ?_
    map_diamond := ?_
    cmProjection := proj
    ker_cmProjection := hker
    cm_characters := ?_
  }, hsurj, (fun _ => rfl), hj⟩
  · intro i s
    have h := oldformPrimitiveTate_det_eq_positiveDiamond H S p k (P i.val.1).level_dvd
      (P i.val.1).isPrimitive hS (P i.val.1).trivialOnSubgroup (P i.val.1).specialization κ s
    rw [(P i.val.1).eigencharacter_eq] at h
    exact h
  · intro s x
    apply split.injective
    rw [jj]
    apply Prod.ext
    · funext i
      change e (ρ s (j x)) i.val = (P i.val.1).rep s (x i)
      rw [he]
      exact congrArg ((P i.val.1).rep s) (congrFun (congrArg Prod.fst (jj x)) i)
    · funext i
      change (split (ρ s (j x))).2 i = 0
      rw [hσ, jj]
      exact map_zero _
  · exact fun d => hj (.inr d⁻¹)
  · intro L
    obtain ⟨L', hLL', h⟩ := hchars L
    exact ⟨L', IntermediateField.fixingSubgroup_antitone
      ((FiniteGaloisIntermediateField.le_iff _ _).mp hLL'), h⟩

theorem exists_primitiveJacobianRealization
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) :
    ∃ R : PrimitiveJacobianRealization M H p k κ (StrongCopies P) (StrongSpace P)
        (SelfTwistCopies P × Fin 2),
      Function.Surjective R.cmProjection ∧
      ∀ i, R.representations i = (P i.val.1).rep := by
  obtain ⟨R, hR, he, _⟩ := exists_heckePrimitiveJacobianRealization P hc hi κ
  exact ⟨R, hR, he⟩

#print axioms exists_heckePrimitiveJacobianRealization
#print axioms finite_intermediateTateEigencharacters
#print axioms exists_primitiveJacobianRealization

end
end Paper60.OggPort
