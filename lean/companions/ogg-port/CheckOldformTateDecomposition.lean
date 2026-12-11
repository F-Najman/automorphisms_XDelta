import CheckIntermediateTateEigenforms

/-! Simultaneous Galois, Hecke and diamond coordinates for the entire
intermediate Jacobian Tate module. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct DirectSum

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH M H)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "ρ" => intermediateTateRepresentation M H p k
local notation "E" => fun a : I => heckeEigenspace T a.val
local notation "ρE" => fun a : I => intermediateTateEigenrepresentation M H S p k a

@[instance_reducible]
private def intermediateTateEigencharactersFintype : Fintype I := by
  classical
  let : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let : FiniteDimensional k W := inferInstance
  exact (heckeEigenspace_iSupIndep T (fun a : GoodHeckeGen M S → k => a)
    Function.injective_id).fintypeNeBotOfFiniteDimensional

/-- The arithmetic decomposition into its finite family of simultaneous
eigenspaces intertwines Galois and the scalar Hecke and diamond actions in
the same coordinates. -/
theorem exists_intermediateTateEigenspaceCoordinates :
    ∃ e : W ≃ₗ[k] (∀ a : I, E a),
      (∀ (s : Gal) (x : W) (a : I), e (ρ s x) a = ρE a s (e x a)) ∧
      ∀ (j : GoodHeckeGen M S) (x : W) (a : I), e (T j x) a = a.val j • e x a := by
  classical
  let : Fintype I := intermediateTateEigencharactersFintype M H S p k
  let e := intermediateTateEigenspaceDecomposition M H S p k
  let u := DirectSum.linearEquivFunOnFintype k I E
  let f := e.toLinearEquiv.symm.trans u
  change ∃ f : W ≃ₗ[k] (∀ a : I, E a), _
  refine ⟨f, ?_, ?_⟩
  · intro s x a
    have hh := e.symm.isIntertwining' s
    have he := LinearMap.congr_fun hh x
    change e.toLinearEquiv.symm (ρ s x) =
      (Representation.directSum (ρE)) s (e.toLinearEquiv.symm x) at he
    change (e.toLinearEquiv.symm (ρ s x)) a = ρE a s ((e.toLinearEquiv.symm x) a)
    rw [he, Representation.directSum_apply, DirectSum.lmap_apply]
  · intro j x a
    let D : (⨁ a : I, E a) →ₗ[k] (⨁ a : I, E a) :=
      DirectSum.lmap (fun a : I => a.val j • (LinearMap.id : E a →ₗ[k] E a))
    have he : e.toLinearMap = DirectSum.coeLinearMap E := rfl
    have hcomm : (T j).comp e.toLinearMap = e.toLinearMap.comp D := by
      apply DirectSum.linearMap_ext
      intro q
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, he, D, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof,
        LinearMap.smul_apply, LinearMap.id_apply]
      exact mem_heckeEigenspace_iff.mp y.property j
    have hh := LinearMap.congr_fun hcomm (e.toLinearEquiv.symm x)
    change T j (e.toLinearEquiv (e.toLinearEquiv.symm x)) =
      e.toLinearEquiv (D (e.toLinearEquiv.symm x)) at hh
    rw [e.toLinearEquiv.apply_symm_apply] at hh
    change (e.toLinearEquiv.symm (T j x)) a = a.val j • (e.toLinearEquiv.symm x) a
    rw [hh, e.toLinearEquiv.symm_apply_apply]
    rfl

variable {V : IntermediateTateEigencharacters M H S p k → Type}
  [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]

/-- Assemble the exact oldform copies into one Galois and Hecke decomposition
of the full arithmetic Tate module. The coordinates retain the arithmetic
packet and the index of the copy within that packet. -/
theorem exists_intermediateTateCopiedCoordinates
    (n : I → ℕ) (τ : (a : I) → Representation k Gal (V a))
    (hcopies : ∀ a : I, ∃ e : E a ≃ₗ[k] (Fin (n a) → V a),
      ∀ s x i, e (ρE a s x) i = τ a s (e x i)) :
    ∃ e : W ≃ₗ[k] (∀ i : Σ a : I, Fin (n a), V i.1),
      (∀ (s : Gal) (x : W) (i : Σ a : I, Fin (n a)), e (ρ s x) i = τ i.1 s (e x i)) ∧
      ∀ (j : GoodHeckeGen M S) (x : W) (i : Σ a : I, Fin (n a)),
        e (T j x) i = i.1.val j • e x i := by
  classical
  obtain ⟨e, heG, heT⟩ := exists_intermediateTateEigenspaceCoordinates M H S p k
  choose f hf using hcopies
  let c := LinearEquiv.piCurry k (fun (a : I) (_ : Fin (n a)) => V a)
  refine ⟨e.trans ((LinearEquiv.piCongrRight f).trans c.symm), ?_, ?_⟩
  · intro s x i
    change f i.1 (e (ρ s x) i.1) i.2 = τ i.1 s (f i.1 (e x i.1) i.2)
    rw [heG, hf]
  · intro j x i
    change f i.1 (e (T j x) i.1) i.2 = i.1.val j • f i.1 (e x i.1) i.2
    rw [heT, map_smul]
    rfl

#print axioms exists_intermediateTateEigenspaceCoordinates
#print axioms exists_intermediateTateCopiedCoordinates

end
end Paper60.OggPort
