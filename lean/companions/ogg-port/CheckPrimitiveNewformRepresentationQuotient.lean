import CheckNewformQuotient
import Theorems.Thm_ModularCurve_JH_tateGaloisRep_eq_one_of_mem_inertiaSubgroupIn

/-! # The primitive Tate block as an arithmetic Galois quotient -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct DirectSum

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "T" => intermediateGoodTateOperator M H S p k
local notation "ρ" => intermediateTateRepresentation M H p k
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "E" => fun a : I => heckeEigenspace T a.val
local notation "σ" => intermediateTateEigenrepresentation M H S p k

/-- Projection to a simultaneous Tate eigenspace is a surjective
Galois intertwiner on the actual arithmetic intermediate Jacobian.
It sends each native good Hecke or diamond operator to the packet scalar. -/
theorem exists_intermediateTateEigenrepresentation_quotient (a : I) :
    ∃ π : Representation.IntertwiningMap ρ (σ a),
      (∀ x : E a, π (x : k ⊗[ℤ_[p]] TateModule p (JH M H)) = x) ∧
      ∀ j v, π (T j v) = a.val j • π v := by
  classical
  let : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let hindep := heckeEigenspace_iSupIndep T (fun a : GoodHeckeGen M S → k => a) Function.injective_id
  let : Fintype I := hindep.fintypeNeBotOfFiniteDimensional
  let e := intermediateTateEigenspaceDecomposition M H S p k
  let P := DirectSum.component k I E a
  let P' : Representation.IntertwiningMap (Representation.directSum σ) (σ a) :=
    P.intertwiningMap_of_isIntertwiningMap _ _ (fun g v => rfl)
  let π := P'.comp e.symm.toIntertwiningMap
  have he (b : I) (x : E b) : e (DirectSum.lof k I E b x) = x.val := by
    change e.toLinearMap (DirectSum.lof k I E b x) = _
    dsimp only [e, intermediateTateEigenspaceDecomposition, heckeEigenspaceSumRepresentationEquiv]
    rw [Representation.Equiv.toLinearMap_mk', heckeEigenspaceSumEquiv_toLinearMap,
      DirectSum.coeLinearMap_lof]
  have hπ (v : ⨁ b : I, E b) : π (e v) = P v := by
    change P (e.symm (e v)) = P v
    rw [e.symm_apply_apply]
  refine ⟨π, fun x => ?_, fun j v => ?_⟩
  · rw [← he a x, hπ, DirectSum.component.lof_self]
  · obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective v
    let L : Module.End k (⨁ b : I, E b) :=
      DirectSum.lmap (fun (b : I) => b.val j • (LinearMap.id : Module.End k (E b)))
    have hT : (T j).comp e.toLinearMap = e.toLinearMap.comp L := by
      apply DirectSum.linearMap_ext
      intro b
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, L, DirectSum.lmap_lof, LinearMap.smul_apply,
        LinearMap.id_apply]
      rw [show e.toLinearMap (DirectSum.lof k I E b x) = x.val from he b x,
        show e.toLinearMap (DirectSum.lof k I E b (b.val j • x)) = (b.val j • x).val
          from he b _]
      exact mem_heckeEigenspace_iff.mp x.property j
    have hv := LinearMap.congr_fun hT v
    change T j (e v) = e (L v) at hv
    change π (T j (e v)) = a.val j • π (e v)
    rw [hv, hπ, hπ]
    rfl

/-- At the primitive level the actual intermediate Tate module has a rank-two
surjective Galois quotient with the native good Hecke and diamond eigenvalues
of every compatible specialized primitive packet. -/
theorem exists_intermediateTateEigenrepresentation_primitiveQuotient
    (hS : S.Finite)
    {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hg : CuspForm.IsPrimitiveForm ε g)
    (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl M) ε (u : ZMod M) = 1)
    (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)).range →+* k) :
    let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS (dvd_refl M) hg htriv f
    Module.finrank k (E a) = 2 ∧
      ∃ π : Representation.IntertwiningMap ρ (σ a), Function.Surjective π ∧
        ∀ j v, π (T j v) = a.val j • π v := by
  let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS (dvd_refl M) hg htriv f
  have hd := finrank_intermediateTateEigenspace_of_primitivePacket M H S p k hS
    (dvd_refl M) hg htriv f
  change Module.finrank k (E a) = 2 * (M / M).divisors.card at hd
  refine ⟨?_, ?_⟩
  · simpa [Nat.div_self (NeZero.pos M)] using hd
  · obtain ⟨π, hπ, hscalar⟩ := exists_intermediateTateEigenrepresentation_quotient M H S p k a
    exact ⟨π, fun x => ⟨x.val, hπ x⟩, hscalar⟩


omit [CharZero k] [IsAlgClosed k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
/-- Each arithmetic Tate block is unramified away from the level and the Tate prime. -/
theorem intermediateTateEigenrepresentation_apply_eq_one_of_mem_inertia
    (a : I) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : γ ∈ A.inertiaSubgroupIn ℚ) :
    σ a γ = 1 := by
  have h : ρ γ = 1 := by
    change (JH.tateGaloisRep M H p γ).baseChange k = 1
    rw [JH.tateGaloisRep_eq_one_of_mem_inertiaSubgroupIn M p H hℓ hℓM hℓp A hA γ hγ,
      LinearMap.baseChange_one]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ρ γ x.val = x.val
  rw [h, one_apply_eq_self]

#print axioms ModularCurve.JH.tateGaloisRep_eq_one_of_mem_inertiaSubgroupIn
#print axioms intermediateTateEigenrepresentation_apply_eq_one_of_mem_inertia
#print axioms exists_intermediateTateEigenrepresentation_quotient
#print axioms exists_intermediateTateEigenrepresentation_primitiveQuotient

end

end Paper60.OggPort
