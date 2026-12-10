import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RepresentationTheory.Irreducible

/-!
# The twisting criterion and twisted operator relations

The algebraic part of Lemma 3.1(a) of *Automorphisms of the modular curves
\(X_\Delta(N)\)*. Over an algebraically closed field, if an irreducible
restriction to a normal subgroup is equivalent to another restriction,
the two ambient representations differ by a character trivial on the subgroup.
The operator calculation of Proposition 3.2 is proved on each tensor block.
-/

namespace Paper60

open Representation

section Twists

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Twisting by a unit-valued character multiplies the action by that character. -/
def scalarTwist (ρ : Representation k G V) (χ : G →* kˣ) : Representation k G V where
  toFun g := (χ g : k) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [map_mul, smul_smul, mul_comm]

@[simp]
theorem scalarTwist_apply (ρ : Representation k G V) (χ : G →* kˣ) (g : G) :
    scalarTwist ρ χ g = (χ g : k) • ρ g :=
  rfl

variable (ρ : Representation k G V) (σ : Representation k G W)
  (H : Subgroup G) [hH : H.Normal]

private abbrev RestrictedHom := IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)

private theorem conj_intertwines (g : G) (f : RestrictedHom ρ σ H) (h : H) (v : V) :
    (ρ.linHom σ g f.toLinearMap) (ρ h v) =
      σ h ((ρ.linHom σ g f.toLinearMap) v) := by
  let h' : H := ⟨g⁻¹ * (h : G) * g, by simpa using hH.conj_mem (h : G) h.property g⁻¹⟩
  have hleft : g⁻¹ * (h : G) = (h' : G) * g⁻¹ := by simp [h', mul_assoc]
  have hright : g * (h' : G) = (h : G) * g := by simp [h', ← mul_assoc]
  have hf (w : V) : f (ρ h' w) = σ h' (f w) := IntertwiningMap.isIntertwining _ _ f h' w
  simp only [Representation.linHom_apply, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply]
  rw [← mul_apply_eq_comp, ← map_mul, hleft, map_mul, mul_apply_eq_comp, hf,
    ← mul_apply_eq_comp, ← map_mul, hright, map_mul, mul_apply_eq_comp]

/-- The ambient group acts on the space of intertwiners of the restrictions to a normal
subgroup by conjugation. -/
private def restrictedHomAction :
    Representation k G (RestrictedHom ρ σ H) where
  toFun g :=
    { toFun := fun f => (ρ.linHom σ g f.toLinearMap).intertwiningMap_of_isIntertwiningMap
        _ _ (conj_intertwines ρ σ H g f)
      map_add' f f' := by
        apply IntertwiningMap.toLinearMap_injective
        exact map_add (ρ.linHom σ g) f.toLinearMap f'.toLinearMap
      map_smul' c f := by
        apply IntertwiningMap.toLinearMap_injective
        exact map_smul (ρ.linHom σ g) c f.toLinearMap }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply IntertwiningMap.toLinearMap_injective
    change ρ.linHom σ 1 f.toLinearMap = f.toLinearMap
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply IntertwiningMap.toLinearMap_injective
    change ρ.linHom σ (g * h) f.toLinearMap =
      ρ.linHom σ g (ρ.linHom σ h f.toLinearMap)
    rw [map_mul, mul_apply_eq_comp]

private theorem restrictedHomAction_apply (h : H) (f : RestrictedHom ρ σ H) :
    restrictedHomAction ρ σ H h f = f := by
  apply IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro v
  change σ h (f (ρ (h : G)⁻¹ v)) = f v
  have hf := IntertwiningMap.isIntertwining _ _ f h (ρ (h : G)⁻¹ v)
  change f (ρ (h : G) (ρ (h : G)⁻¹ v)) = σ h (f (ρ (h : G)⁻¹ v)) at hf
  simpa only [Representation.self_inv_apply] using hf.symm

omit hH in
private theorem restrictedHom_finrank [IsAlgClosed k] [FiniteDimensional k V]
    [Representation.IsIrreducible (ρ.comp H.subtype)]
    (e : Representation.Equiv (ρ.comp H.subtype) (σ.comp H.subtype)) :
    Module.finrank k (RestrictedHom ρ σ H) = 1 := by
  let ef := e.toIntertwiningMap
  let ei := e.symm.toIntertwiningMap
  let equiv : IntertwiningMap (ρ.comp H.subtype) (ρ.comp H.subtype) ≃ₗ[k]
      RestrictedHom ρ σ H :=
    { toLinearMap := IntertwiningMap.llcomp _ _ _ ef
      invFun := fun f => ei.comp f
      left_inv := fun f => by
        apply IntertwiningMap.toLinearMap_injective
        ext v
        change e.symm (e (f v)) = f v
        exact e.symm_apply_apply _
      right_inv := fun f => by
        apply IntertwiningMap.toLinearMap_injective
        ext v
        change e (e.symm (f v)) = f v
        exact e.apply_symm_apply _ }
  rw [← equiv.finrank_eq, Representation.IsIrreducible.finrank_intertwiningMap_self]

/-- An irreducible finite-dimensional restriction to a normal subgroup over an algebraically
closed field determines the ambient representation up to a character trivial on the subgroup.
This is the representation-theoretic part of Lemma 3.1(a). -/
theorem restrict_equiv_iff_scalarTwist [IsAlgClosed k] [FiniteDimensional k V]
    [Representation.IsIrreducible (ρ.comp H.subtype)] :
    Nonempty (Representation.Equiv (ρ.comp H.subtype) (σ.comp H.subtype)) ↔
      ∃ χ : G →* kˣ, (∀ h : H, χ h = 1) ∧ Nonempty ((scalarTwist ρ χ).Equiv σ) := by
  constructor
  · rintro ⟨e⟩
    let A := restrictedHomAction ρ σ H
    let L := LinearEquiv.smul_id_of_finrank_eq_one (restrictedHom_finrank ρ σ H e)
    have hL (c : k) : L c = c • LinearMap.id := rfl
    let χ₀ : G →* k :=
      { toFun := fun g => L.symm (A g)
        map_one' := by
          apply L.injective
          rw [LinearEquiv.apply_symm_apply, hL, map_one, one_smul]
          rfl
        map_mul' g h := by
          apply L.injective
          rw [LinearEquiv.apply_symm_apply, map_mul, hL, mul_smul]
          have hg : A g = L (L.symm (A g)) := (L.apply_symm_apply _).symm
          have hh : A h = L (L.symm (A h)) := (L.apply_symm_apply _).symm
          conv_lhs =>
            rw [hg, hh]
            simp only [hL]
          ext f
          simp [smul_smul, mul_comm] }
    have hA (g : G) : A g = χ₀ g • LinearMap.id :=
      (L.apply_symm_apply (A g)).symm
    refine ⟨χ₀.toHomUnits, ?_, ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩⟩
    · intro h
      apply Units.ext
      change χ₀ h = 1
      apply L.injective
      rw [hL 1, one_smul]
      change L (L.symm (A h)) = LinearMap.id
      rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.ext (restrictedHomAction_apply ρ σ H h)
    · intro g
      apply LinearMap.ext
      intro v
      have h := LinearMap.congr_fun (hA g) e.toIntertwiningMap
      have hv := congrArg (fun f : RestrictedHom ρ σ H => f (ρ g v)) h
      change σ g (e (ρ g⁻¹ (ρ g v))) = χ₀ g • e (ρ g v) at hv
      rw [Representation.inv_self_apply] at hv
      change e (χ₀ g • ρ g v) = σ g (e v)
      rw [map_smul, hv]
  · rintro ⟨χ, hχ, ⟨e⟩⟩
    refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩
    intro h
    apply LinearMap.ext
    intro v
    have hv := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (h : G) v
    change e ((χ h : k) • ρ h v) = _ at hv
    simpa [hχ h] using hv

/-- The twisting character in Lemma 3.1(a) can be taken on the quotient by the
normal subgroup. -/
theorem restrict_equiv_iff_quotientScalarTwist [IsAlgClosed k] [FiniteDimensional k V]
    [Representation.IsIrreducible (ρ.comp H.subtype)] :
    Nonempty (Representation.Equiv (ρ.comp H.subtype) (σ.comp H.subtype)) ↔
      ∃ χ : G ⧸ H →* kˣ, Nonempty ((scalarTwist ρ (χ.comp (QuotientGroup.mk' H))).Equiv σ) := by
  rw [restrict_equiv_iff_scalarTwist ρ σ H]
  constructor
  · rintro ⟨χ, hχ, e⟩
    exact ⟨QuotientGroup.lift H χ (fun g hg => hχ ⟨g, hg⟩), e⟩
  · rintro ⟨χ, e⟩
    refine ⟨χ.comp (QuotientGroup.mk' H), ?_, e⟩
    intro h
    change χ ((h : G) : G ⧸ H) = 1
    rw [(QuotientGroup.eq_one_iff (h : G)).mpr h.property, map_one]

end Twists

section Operators

open TensorProduct

variable {k G Q V M : Type*} [Field k] [Group G] [Group Q]
  [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

private theorem conjugation_mul (A : Representation k Q M) (d : Q) (U : Module.End k M) :
    (A.linHom A d U) * A d = A d * U := by
  rw [Representation.linHom_apply, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    mul_assoc, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- The three identities of Proposition 3.2 on a single tensor block. The group acts on
the block by `ρ ⊗ (A ∘ q)` and the automorphism acts as `1 ⊗ U`. The diamond identity
is written after multiplication on the right by the diamond operator. -/
theorem twist_block_operator_relations (q : G →* Q) (ρ : Representation k G V)
    (A : Representation k Q M) (U : Module.End k M) :
    let block := ρ.tprod (A.comp q)
    let u : Module.End k (V ⊗[k] M) := TensorProduct.map 1 U
    let conjugate := fun g => block.linHom block g u
    (∀ g : G, q g = 1 → conjugate g = u) ∧
    (∀ (g : G) (d : Q) (c : k), q g = d ^ 2 →
      let diamond := c • TensorProduct.map (1 : Module.End k V) (A d ^ 2)
      diamond * u = conjugate g * diamond) ∧
    (∀ (g : G) (d : Q) (a : k), q g = d →
      let hecke := a • TensorProduct.map (1 : Module.End k V) (A d)
      hecke * u = conjugate g * hecke) := by
  dsimp only
  have conjugate (g : G) :
      ((ρ.tprod (A.comp q)).linHom (ρ.tprod (A.comp q)) g (TensorProduct.map 1 U)) =
        TensorProduct.map (1 : Module.End k V) (A.linHom A (q g) U) := by
    simp only [Representation.linHom_apply, Representation.tprod_apply,
      MonoidHom.comp_apply, ← Module.End.mul_eq_comp, ← TensorProduct.map_mul, one_mul,
      ← map_mul, mul_inv_cancel, map_one, map_inv]
  have commute (g : G) (a : k) :
      (a • TensorProduct.map (1 : Module.End k V) (A (q g))) * TensorProduct.map 1 U =
        ((ρ.tprod (A.comp q)).linHom (ρ.tprod (A.comp q)) g (TensorProduct.map 1 U)) *
          (a • TensorProduct.map (1 : Module.End k V) (A (q g))) := by
    rw [conjugate, smul_mul_assoc, mul_smul_comm, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, conjugation_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [conjugate, hg, map_one]
    rfl
  · intro g d c hg
    simpa only [hg, map_pow] using commute g c
  · intro g d a hg
    simpa only [hg] using commute g a

end Operators

end Paper60
