import CheckCMSelfTwist
import Mathlib.FieldTheory.Galois.Profinite

/-! # A common splitting field and fixed character coordinates for the CM quotient -/

set_option autoImplicit false

namespace Paper60.OggPort

open scoped Topology

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
local notation "FG" => FiniteGaloisIntermediateField ℚ ℚbar

variable {ι k : Type*} [Finite ι] [Field k] [CharZero k] [TopologicalSpace k] [T1Space k]

omit [Finite ι] in
/-- Every continuous quadratic character has an open kernel in the Krull topology. -/
theorem isOpen_ker_continuous_quadratic_character (χ : Gal →* kˣ)
    (hχ : Continuous fun γ => (χ γ : k)) (hχ₂ : ∀ γ, χ γ ^ 2 = 1) :
    IsOpen (χ.ker : Set Gal) := by
  have he : (χ.ker : Set Gal) = (fun γ => (χ γ : k)) ⁻¹' {x : k | x ≠ -1} := by
    ext γ
    have hsq : (χ γ : k) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : kˣ => (u : k)) (hχ₂ γ)
    change χ γ = 1 ↔ (χ γ : k) ≠ -1
    constructor
    · intro h
      rw [h, Units.val_one]
      exact fun he => one_ne_zero (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp he))
    · intro h
      exact Units.ext ((sq_eq_one_iff.mp hsq).resolve_right h)
  rw [he]
  exact isOpen_ne.preimage hχ

/-- A single finite Galois field extending the prescribed field kills all
members of a finite family of continuous quadratic characters. -/
theorem exists_finiteGalois_fixingSubgroup_le_quadKernels (L : FG)
    (χ : ι → Gal →* kˣ) (hχ : ∀ i, Continuous fun γ => (χ i γ : k))
    (hχ₂ : ∀ i γ, χ i γ ^ 2 = 1) :
    ∃ L' : FG, L ≤ L' ∧ ∀ i, L'.toIntermediateField.fixingSubgroup ≤ (χ i).ker := by
  let U := ⋂ i, ((χ i).ker : Set Gal)
  have hopen : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_ker_continuous_quadratic_character (χ i) (hχ i) (hχ₂ i)
  have h1 : (1 : Gal) ∈ U := Set.mem_iInter.mpr (fun i => (χ i).ker.one_mem)
  obtain ⟨F, hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).mp (hopen.mem_nhds h1)
  refine ⟨L ⊔ F, le_sup_left, fun i γ hγ => ?_⟩
  have hsub : F.toIntermediateField ≤ (L ⊔ F).toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_right
  have hγ' := IntermediateField.fixingSubgroup_antitone hsub hγ
  exact Set.mem_iInter.mp (hF hγ') i

variable [IsAlgClosed k]
variable {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

omit [IsAlgClosed k] in
/-- Given a fixed decomposition into a non-CM part and indexed CM copies, the
individual character coordinates supply one fixed CM projection. Its kernel is
exactly the embedded non-CM part. Over a sufficiently large finite Galois field
the coordinates of this same projection are characters. -/
theorem exists_cmProjection_and_characters_of_kernelCoordinates
    (ρ : Representation k Gal W)
    (split : W ≃ₗ[k] U × (∀ i, V i)) (σ : ∀ i, Representation k Gal (V i))
    (hσ : ∀ γ x i, (split (ρ γ x)).2 i = σ i γ ((split x).2 i))
    (χ : ι → Gal →* kˣ) (hχ : ∀ i, Continuous fun γ => (χ i γ : k))
    (hχ₂ : ∀ i γ, χ i γ ^ 2 = 1)
    (hcoord : ∀ i, ∃ (E : V i ≃ₗ[k] (Fin 2 → k)) (φ : Fin 2 → (χ i).ker →* kˣ),
      ∀ (γ : (χ i).ker) (x : V i) (j : Fin 2), E (σ i γ x) j = (φ j γ : k) * E x j) :
    ∃ P : W →ₗ[k] (ι × Fin 2 → k), Function.Surjective P ∧
      LinearMap.ker P = LinearMap.range (split.symm.toLinearMap.comp (LinearMap.inl k U (∀ i, V i))) ∧
      ∀ L : FG, ∃ (L' : FG) (_ : L ≤ L')
        (φ : ι × Fin 2 → L'.toIntermediateField.fixingSubgroup →* kˣ),
          ∀ (γ : L'.toIntermediateField.fixingSubgroup) (x : W) (j : ι × Fin 2),
            P (ρ γ x) j = (φ j γ : k) * P x j := by
  classical
  choose E φ hφ using hcoord
  let Q : (∀ i, V i) ≃ₗ[k] (ι × Fin 2 → k) :=
    { toFun := fun x j => E j.1 (x j.1) j.2
      map_add' := fun x y => by ext j; exact congrFun (map_add (E j.1) (x j.1) (y j.1)) j.2
      map_smul' := fun c x => by ext j; exact congrFun (map_smul (E j.1) c (x j.1)) j.2
      invFun := fun x i => (E i).symm (fun j => x (i, j))
      left_inv := fun x => funext (fun i => (E i).symm_apply_apply (x i))
      right_inv := fun x => funext (fun j => congrFun ((E j.1).apply_symm_apply _) j.2) }
  let P := Q.toLinearMap.comp ((LinearMap.snd k U (∀ i, V i)).comp split.toLinearMap)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro y
    refine ⟨split.symm (0, Q.symm y), ?_⟩
    change Q (split (split.symm (0, Q.symm y))).2 = y
    rw [split.apply_symm_apply, Q.apply_symm_apply]
  · ext x
    constructor
    · intro hx
      have hz : (split x).2 = 0 := by
        apply Q.injective
        rw [map_zero]
        exact LinearMap.mem_ker.mp hx
      refine ⟨(split x).1, ?_⟩
      change split.symm ((split x).1, 0) = x
      rw [← hz, Prod.mk.eta, split.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      apply LinearMap.mem_ker.mpr
      change Q (split (split.symm (u, 0))).2 = 0
      rw [split.apply_symm_apply, map_zero]
  · intro L
    obtain ⟨L', hLL', hL'⟩ := exists_finiteGalois_fixingSubgroup_le_quadKernels L χ hχ hχ₂
    refine ⟨L', hLL', fun j => (φ j.1 j.2).comp (Subgroup.inclusion (hL' j.1)), ?_⟩
    intro γ x j
    let γ' : (χ j.1).ker := Subgroup.inclusion (hL' j.1) γ
    change E j.1 ((split (ρ γ x)).2 j.1) j.2 =
      (φ j.1 j.2 γ' : k) * E j.1 ((split x).2 j.1) j.2
    rw [hσ]
    exact hφ j.1 γ' ((split x).2 j.1) j.2

/-- Quadratic self-twists give a fixed CM projection with character coordinates
over a common finite Galois extension. -/
theorem exists_cmProjection_and_characters_of_quadraticSelfTwists
    (ρ : Representation k Gal W)
    (split : W ≃ₗ[k] U × (∀ i, V i)) (σ : ∀ i, Representation k Gal (V i))
    (hσ : ∀ γ x i, (split (ρ γ x)).2 i = σ i γ ((split x).2 i))
    (hdim : ∀ i, Module.finrank k (V i) = 2)
    (χ : ι → Gal →* kˣ) (hχ : ∀ i, Continuous fun γ => (χ i γ : k))
    (hχ₀ : ∀ i, χ i ≠ 1) (hχ₂ : ∀ i γ, χ i γ ^ 2 = 1)
    (e : ∀ i, Nonempty ((σ i).Equiv (scalarTwist (σ i) (χ i)))) :
    ∃ P : W →ₗ[k] (ι × Fin 2 → k), Function.Surjective P ∧
      LinearMap.ker P = LinearMap.range (split.symm.toLinearMap.comp (LinearMap.inl k U (∀ i, V i))) ∧
      ∀ L : FG, ∃ (L' : FG) (_ : L ≤ L')
        (φ : ι × Fin 2 → L'.toIntermediateField.fixingSubgroup →* kˣ),
          ∀ (γ : L'.toIntermediateField.fixingSubgroup) (x : W) (j : ι × Fin 2),
            P (ρ γ x) j = (φ j γ : k) * P x j := by
  classical
  exact exists_cmProjection_and_characters_of_kernelCoordinates ρ split σ hσ χ hχ hχ₂
    (fun i => exists_character_coordinates_of_quadratic_selfTwist
      (σ i) (hdim i) (χ i) (hχ₀ i) (hχ₂ i) (Classical.choice (e i)))

#print axioms isOpen_ker_continuous_quadratic_character
#print axioms exists_finiteGalois_fixingSubgroup_le_quadKernels
#print axioms exists_cmProjection_and_characters_of_kernelCoordinates
#print axioms exists_cmProjection_and_characters_of_quadraticSelfTwists

end

end Paper60.OggPort
