import WeightedQuotient
import Theorems.Thm_PeriodPair_discriminant_ne_zero
import Theorems.Thm_PeriodPair_jLattice_ofTau
import Theorems.Thm_PeriodPair_isUniformization_toPoint
import Theorems.Thm_PeriodPair_exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul
import Theorems.Thm_PeriodPair_exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH image_orb)

abbrev pair (z : ℍ) := PeriodPair.ofTau z
-- This companion is built on the joint FLT slice, where `prepare_joint.py` renames FLT's
-- `PeriodPair.weierstrassCurve` and its coefficient lemmas (TauCeti has the same names).
abbrev curve (z : ℍ) := (pair z).weierstrassCurveFLT
abbrev EC (z : ℍ) := (curve z).toAffine.Point
abbrev point (z : ℍ) := (pair z).toPoint (pair z).discriminant_ne_zero

theorem curve_elliptic (z : ℍ) : (curve z).IsElliptic :=
  (WeierstrassCurve.isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (pair z).discriminant_ne_zero.weierstrassCurve_Δ_ne_zero)

attribute [local instance] curve_elliptic

theorem curve_j (z : ℍ) : (curve z).j = TauCeti.ModularForm.j z := by
  rw [WeierstrassCurve.j_eq, mul_comm, ← div_eq_mul_inv]
  exact ((pair z).jLattice_eq_c₄_pow_three_div_Δ).symm.trans (PeriodPair.jLattice_ofTau z)

def pointMap (z : ℍ) : ℂ →ₗ[ℤ] EC z :=
  (show ℂ →+ EC z from
    { toFun := point z
      map_zero' := (pair z).toPoint_zero _
      map_add' := ((pair z).isUniformization_toPoint (pair z).discriminant_ne_zero).1 }).toIntLinearMap

theorem point_zero (z : ℍ) (x : ℂ) : point z x = 0 ↔ x ∈ (pair z).lattice :=
  ⟨((pair z).isUniformization_toPoint (pair z).discriminant_ne_zero).2.2 x, (pair z).toPoint_of_mem _⟩

theorem point_ker (z : ℍ) : (pointMap z).ker = (pair z).lattice :=
  Submodule.ext (fun x => point_zero z x)

theorem point_surj (z : ℍ) : Function.Surjective (pointMap z) :=
  ((pair z).isUniformization_toPoint (pair z).discriminant_ne_zero).2.1

def uniformize (z : ℍ) : normalizedTorus z ≃ₗ[ℤ] EC z :=
  (Submodule.quotEquivOfEq _ _ (point_ker z).symm).trans
    ((pointMap z).quotKerEquivOfSurjective (point_surj z))

@[simp] theorem uniformize_mk (z : ℍ) (x : ℂ) :
    uniformize z (torusPoint z x) = point z x := by
  change (pointMap z).quotKerEquivOfSurjective (point_surj z)
    (Submodule.quotEquivOfEq _ _ (point_ker z).symm (Submodule.Quotient.mk x)) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem point_order (z : ℍ) (N : ℕ) [NeZero N] : addOrderOf (point z (1 / (N : ℂ))) = N :=
  ((uniformize z).toAddEquiv.addOrderOf_eq (normalizedMark N z)).trans (normalizedMark_addOrderOf N z)

def marking {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (z : ℍ) : XH (EC z) N Δ :=
  ⟨orb Δ (point z (1 / (N : ℂ))), _, point_order z N, rfl⟩

theorem uniformize_marks {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (z : ℍ) :
    uniformize z '' (marks Δ z).val = (marking Δ z).val := by
  change (uniformize z).toLinearMap.toAddMonoidHom '' orb Δ (normalizedMark N z) = _
  rw [image_orb]
  exact congrArg (orb Δ) (uniformize_mk z _)

/-- Rational maps in the Weierstrass coordinates of the two elliptic curves. -/
abbrev Rational {z w : ℍ} (f : EC z →+ EC w) : Prop :=
  f ∈ WeierstrassCurve.rationalHomSet ℂ (curve z) (curve w)

theorem rational_of_scalar {z w : ℍ} (f : EC z →+ EC w) (a : ℂ)
    (h : ∀ x, f (point z x) = point w (a * x)) : Rational (z := z) (w := w) f := by
  have ha (l : ℂ) (hl : l ∈ (pair z).lattice) : a * l ∈ (pair w).lattice := by
    rw [← point_zero, ← h, (point_zero z _).mpr hl, map_zero]
  obtain ⟨g, hg, he⟩ := (pair z).exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul
    (pair w) (pair z).discriminant_ne_zero (pair w).discriminant_ne_zero a ha
  have hfg : f = g := by
    ext y
    obtain ⟨x, rfl⟩ := point_surj z y
    exact (h x).trans (he x).symm
  rw [hfg]
  exact hg

theorem scalar_of_rational {z w : ℍ} {f : EC z →+ EC w} (hf : Rational (z := z) (w := w) f) :
    ∃ a : ℂ, ∀ x, f (point z x) = point w (a * x) :=
  (pair z).exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet
    (pair w) (pair z).discriminant_ne_zero (pair w).discriminant_ne_zero hf

section Transport

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E']

def mapLines (e : E ≃ₗ[ℤ] E') (ℓ : ℕ) : Lines ℓ E ≃ Lines ℓ E' := by
  let m : Submodule ℤ E ≃ Submodule ℤ E' := {
    toFun := Submodule.map e.toLinearMap
    invFun := Submodule.map e.symm.toLinearMap
    left_inv := fun C => by
      rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm,
        Submodule.comap_map_eq_of_injective e.injective]
    right_inv := fun C => by
      rw [Submodule.map_equiv_eq_comap_symm, Submodule.comap_map_eq_of_injective e.symm.injective] }
  refine m.subtypeEquiv fun C => ?_
  have h : Nat.card C = Nat.card (m C) :=
    Nat.card_congr (Submodule.equivMapOfInjective e.toLinearMap e.injective C).toEquiv
  exact iff_of_eq (congrArg (· = ℓ) h)

theorem mem_mapLines (e : E ≃ₗ[ℤ] E') {ℓ : ℕ} (C : Lines ℓ E) (x : E) :
    e x ∈ (mapLines e ℓ C).val ↔ x ∈ C.val := by
  change e x ∈ C.val.map e.toLinearMap ↔ _
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  change e.symm (e x) ∈ C.val ↔ _
  rw [e.symm_apply_apply]

end Transport

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

/-- A rational surjective homomorphism of complex elliptic curves, retaining
both the specified subgroup and the full marking. -/
structure Isogeny (Δ : Subgroup (ZMod N)ˣ) {z : ℍ} (C : Submodule ℤ (EC z)) (w : ℍ) where
  map : EC z →+ EC w
  rational : Rational (z := z) (w := w) map
  surjective : Function.Surjective map
  kernel : map.toIntLinearMap.ker = C
  marked : map '' (marking Δ z).val = (marking Δ w).val

def TorusArrow.toIsogeny {z w : ℍ} (C : Lines ℓ (normalizedTorus z))
    (f : TorusArrow Δ C.val w) :
    Isogeny Δ (mapLines (uniformize z) ℓ C).val w := by
  let φ := ((uniformize w).toLinearMap.comp
    (f.map.comp (uniformize z).symm.toLinearMap)).toAddMonoidHom
  have hφ (x : normalizedTorus z) : φ (uniformize z x) = uniformize w (f.map x) := by
    change uniformize w (f.map ((uniformize z).symm (uniformize z x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨φ, rational_of_scalar φ f.scalar ?_, (uniformize w).surjective.comp
    (f.surj.comp (uniformize z).symm.surjective), ?_, ?_⟩
  · intro x
    rw [← uniformize_mk, hφ, f.onCover, uniformize_mk]
  · ext x
    obtain ⟨x, rfl⟩ := (uniformize z).surjective x
    change φ (uniformize z x) = 0 ↔ _
    rw [mem_mapLines, hφ, map_eq_zero_iff _ (uniformize w).injective, ← LinearMap.mem_ker, f.kernel]
  · rw [← uniformize_marks, ← uniformize_marks, ← f.marked, Set.image_image, Set.image_image]
    simp only [hφ]

end Paper60.Weighted
