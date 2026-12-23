import WeberPresentation
import Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply_of_mem_rationalHomSet_baseChange
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_map_eq_map_apply
import Theorems.Thm_WeierstrassCurve_surjective_of_mem_rationalHomSet

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra Paper60.Descent Paper60.Weighted
open OnePoint
open scoped Real OnePoint

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "X" => Analytic.Curve ΓΔ

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

variable {V U : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ} {t : XH U.toAffine.Point N Δ}
  {z w : ℍ}

section Torsion
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

theorem torsion_card (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] :
    Nat.card (Torsion n W.toAffine.Point) = n^2 := by
  have hn : (n : K) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [← card_torsion_of_isAlgClosed (K := K) W hn]
  exact Nat.card_congr (Equiv.subtypeEquivProp (funext fun x => propext (by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]; rfl)))

theorem torsion_finite (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] :
    Finite (Torsion n W.toAffine.Point) := by
  apply (Nat.card_pos_iff.mp _).2
  rw [torsion_card]
  exact pow_pos (NeZero.pos n) _

end Torsion

theorem scalar_torsion (ι : Qbar →ₐ[ℚ] ℂ) (V : WeierstrassCurve Qbar) [V.IsElliptic]
    (n : ℕ) [NeZero n] (P : (V.map ι.toRingHom).toAffine.Point) (hP : n • P = 0) :
    ∃ Q : V.toAffine.Point, scalar ι V Q = P := by
  let f : Torsion n V.toAffine.Point → Torsion n (V.map ι.toRingHom).toAffine.Point :=
    fun Q => ⟨scalar ι V Q.val, by rw [← map_nsmul, Q.property, map_zero]⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (ringPointMap_injective _ _ (congrArg Subtype.val h))
  have := torsion_finite V n
  have := torsion_finite (V.map ι.toRingHom) n
  have hs : Function.Surjective f := by
    exact ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [torsion_card, torsion_card]⟩).2
  obtain ⟨Q, hQ⟩ := hs ⟨P,hP⟩
  exact ⟨Q.val, congrArg Subtype.val hQ⟩

namespace Presentation
variable (p : Presentation ι V s z)

def embed : V.toAffine.Point →+ EC z := p.iso.e.toAddMonoidHom.comp (scalar ι V)

theorem injective : Function.Injective p.embed :=
  p.iso.e.injective.comp (ringPointMap_injective _ _)

theorem marking_image : p.embed '' s.val = (marking Δ z).val := by
  rw [← p.marked, Set.image_image]
  rfl

theorem torsion [V.IsElliptic] (n : ℕ) [NeZero n] (P : EC z) (hP : n • P = 0) :
    ∃ Q : V.toAffine.Point, p.embed Q = P := by
  obtain ⟨Q, hQ⟩ := scalar_torsion ι V n (p.iso.e.symm P)
    (by rw [← map_nsmul, hP, map_zero])
  exact ⟨Q, (congrArg p.iso.e hQ).trans (p.iso.e.apply_symm_apply _)⟩

variable (ℓ : ℕ) [NeZero ℓ] [V.IsElliptic]

def lines : Lines ℓ V.toAffine.Point ≃ Cyclic ℓ z := by
  let f := p.embed.toIntLinearMap
  have hf : Function.Injective f := p.injective
  let m : Lines ℓ V.toAffine.Point → Cyclic ℓ z := fun C =>
    ⟨C.val.map f, (Nat.card_congr (Submodule.equivMapOfInjective f hf C.val).symm.toEquiv).trans C.2⟩
  apply Equiv.ofBijective m
  constructor
  · intro C D h
    have e : C.val.map f = D.val.map f := congrArg Subtype.val h
    apply Subtype.ext
    rw [← Submodule.comap_map_eq_of_injective hf C.val, e, Submodule.comap_map_eq_of_injective hf]
  · intro D
    let C := D.val.comap f
    have he : C.map f = D.val := by
      apply Submodule.map_comap_eq_of_le
      exact fun P hP => p.torsion ℓ P (line_annihilate D ⟨P,hP⟩)
    have hc : Nat.card C = ℓ := by
      rw [Nat.card_congr (Submodule.equivMapOfInjective f hf C).toEquiv, he, D.2]
    exact ⟨⟨C, hc⟩, Subtype.ext he⟩

theorem lines_val (C : Lines ℓ V.toAffine.Point) :
    (p.lines ℓ C).val = C.val.map p.embed.toIntLinearMap := rfl

theorem mem_lines (C : Lines ℓ V.toAffine.Point) (Q : V.toAffine.Point) :
    p.embed Q ∈ (p.lines ℓ C).val ↔ Q ∈ C.val := by
  rw [p.lines_val]
  exact show Q ∈ Submodule.comap p.embed.toIntLinearMap (C.val.map p.embed.toIntLinearMap) ↔ _ by
    rw [Submodule.comap_map_eq_of_injective (show Function.Injective p.embed.toIntLinearMap from p.injective)]

end Presentation

end Paper60.Weber
