import WeightedSum
import WeightedKernels
import Theorems.Thm_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j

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
  (orb XH mem_orb_self orb_eq_of_mem mem_Hpm_of_mem image_orb)
open private modularLatticeScale modularLatticeScale_ne_zero normalizedMark_zsmul_eq_of_intCast_eq
  from CheckPaper60DiamondNormalization

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "X" => Analytic.Curve ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

/-- The marking is the orbit of the point 1/N. -/
def marks (Δ : Subgroup (ZMod N)ˣ) (z : ℍ) : XH (normalizedTorus z) N Δ :=
  ⟨orb Δ (normalizedMark N z), _, normalizedMark_addOrderOf N z, rfl⟩

abbrev torusPoint (z : ℍ) : ℂ →ₗ[ℤ] normalizedTorus z := (PeriodPair.ofTau z).lattice.mkQ

private theorem inv_change (g : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    (modularTorusEquiv g z).symm (torusPoint z x) =
      torusPoint (g • z) ((modularLatticeScale g z)⁻¹ * x) := by
  apply (modularTorusEquiv g z).injective
  rw [LinearEquiv.apply_symm_apply]
  change torusPoint z x = torusPoint z (modularLatticeScale g z * ((modularLatticeScale g z)⁻¹ * x))
  rw [← mul_assoc, mul_inv_cancel₀ (modularLatticeScale_ne_zero g z), one_mul]

theorem marks_change (g : ΓΔ) (z : ℍ) :
    modularTorusEquiv g.val z '' (marks Δ (g.val • z)).val = (marks Δ z).val := by
  obtain ⟨d, hd, hdz, he⟩ := modularTorusEquiv_gammaDelta_mark g z
  change (modularTorusEquiv g.val z).toLinearMap.toAddMonoidHom ''
    orb Δ (normalizedMark N (g.val • z)) = orb Δ (normalizedMark N z)
  rw [image_orb]
  apply orb_eq_of_mem Δ
  · simpa only [normalizedMark_addOrderOf] using addOrderOf_nsmul_eq_zero (normalizedMark N z)
  · refine ⟨d, mem_Hpm_of_mem Δ hd, he.trans ?_⟩
    rw [← natCast_zsmul]
    exact normalizedMark_zsmul_eq_of_intCast_eq z (by simp [← hdz])

/-- A quotient map induced by a nonzero complex scalar, with the specified kernel
and the image of the whole marking. -/
structure TorusArrow (Δ : Subgroup (ZMod N)ˣ) {z : ℍ}
    (C : Submodule ℤ (normalizedTorus z)) (w : ℍ) where
  map : normalizedTorus z →ₗ[ℤ] normalizedTorus w
  scalar : ℂ
  ne : scalar ≠ 0
  onCover : ∀ x : ℂ, map (torusPoint z x) = torusPoint w (scalar * x)
  surj : Function.Surjective map
  kernel : map.ker = C
  marked : map '' (marks Δ z).val = (marks Δ w).val

theorem TorusArrow.quotient {z w : ℍ} {C : Submodule ℤ (normalizedTorus z)}
    (f : TorusArrow Δ C w) :
    ∃ e : (normalizedTorus z ⧸ C) ≃ₗ[ℤ] normalizedTorus w,
      (∀ x, e (C.mkQ x) = f.map x) ∧ e '' (C.mkQ '' (marks Δ z).val) = (marks Δ w).val := by
  let e := (Submodule.quotEquivOfEq C f.map.ker f.kernel.symm).trans
    (f.map.quotKerEquivOfSurjective f.surj)
  have he (x : normalizedTorus z) : e (C.mkQ x) = f.map x := by
    change f.map.quotKerEquivOfSurjective f.surj ((Submodule.quotEquivOfEq C f.map.ker f.kernel.symm)
      (Submodule.Quotient.mk x)) = _
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨e, he, ?_⟩
  rw [Set.image_image]
  simpa only [he] using f.marked

theorem diagonal_arrow (hg : ¬ ℓ ∣ N) (z : ℍ) (g : ΓΔ) :
    Nonempty (TorusArrow Δ (ℤ ∙ generator ℓ z g.val)
      ((goodPrimeDiamondRepresentative N ℓ hg).val •
        (ModularForm.heckeDiagMatrix ℓ • (g.val • z)))) := by
  let δ := goodPrimeDiamondRepresentative N ℓ hg
  have hd : (CohCarrier.gamma0Units N δ : ZMod N) = ℓ :=
    congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) (goodPrimeDiamondRepresentative_label N ℓ hg)
  let t := g.val • z
  let u := ModularForm.heckeDiagMatrix ℓ • t
  let a := modularTorusEquiv g.val z
  let b := modularTorusEquiv δ.val u
  let d := toricCyclicQuotient t (Fact.out : ℓ.Prime).ne_zero
  let f := b.symm.toLinearMap.comp (d.comp a.symm.toLinearMap)
  refine ⟨⟨f, (modularLatticeScale δ.val u)⁻¹ * ↑ℓ * (modularLatticeScale g.val z)⁻¹,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (modularLatticeScale_ne_zero _ _)) hℓ)
      (inv_ne_zero (modularLatticeScale_ne_zero _ _))
  · intro x
    change b.symm (d (a.symm (torusPoint z x))) = _
    rw [show a = modularTorusEquiv g.val z from rfl, inv_change]
    change (modularTorusEquiv δ.val u).symm
      (torusPoint u ((ℓ : ℂ) * ((modularLatticeScale g.val z)⁻¹ * x))) = _
    rw [inv_change, mul_assoc, mul_assoc]
  · exact b.symm.surjective.comp
      ((toricCyclicQuotient_surjective t (Fact.out : ℓ.Prime).ne_zero).comp a.symm.surjective)
  · ext x
    change b.symm (d (a.symm x)) = 0 ↔ x ∈ ℤ ∙ (a (normalizedMark ℓ t))
    rw [map_eq_zero_iff b.symm b.symm.injective, ← LinearMap.mem_ker, toricCyclicQuotient_ker,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    apply exists_congr
    intro k
    rw [← a.injective.eq_iff (a := k • normalizedMark ℓ t), a.apply_symm_apply, map_zsmul]
  · change f '' (marks Δ z).val = orb Δ (normalizedMark N (δ.val • u))
    rw [← marks_change g, Set.image_image]
    have he (x : normalizedTorus t) : f (a x) = b.symm (d x) := by
      change b.symm (d (a.symm (a x))) = _
      rw [a.symm_apply_apply]
    change (fun x => f (a x)) '' orb Δ (normalizedMark N t) = _
    simp only [he]
    change (b.symm.toLinearMap.comp d).toAddMonoidHom '' orb Δ (normalizedMark N t) = _
    rw [image_orb]
    exact congrArg (orb Δ) (toricCyclicQuotient_markedDiamond N t
      (Fact.out : ℓ.Prime).ne_zero δ hd)

theorem target_arrow (hg : ¬ ℓ ∣ N) (z : ℍ) (c : Branch N ℓ Δ) :
    ∃ w : ℍ, target hg z c = qG w ∧ Nonempty (TorusArrow Δ (kernelLine z c).val w) := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    rw [kernelLine_mk, target_mk]
    exact ⟨_, rfl, diagonal_arrow hg z g⁻¹⟩

/-- The arrow indexed by a subgroup C has the quotient torus and the image
of the given marking as its target. -/
def quotientPoint (Δ : Subgroup (ZMod N)ˣ) (hg : ¬ ℓ ∣ N) (z : ℍ)
    (C : Lines ℓ (normalizedTorus z)) : Analytic.Curve (gammaDelta N Δ) :=
  target hg z ((kernelEquiv Δ hg z).symm C)

theorem quotientPoint_spec (hg : ¬ ℓ ∣ N) (z : ℍ) (C : Lines ℓ (normalizedTorus z)) :
    ∃ w : ℍ, quotientPoint Δ hg z C = qG w ∧ Nonempty (TorusArrow Δ C.val w) := by
  obtain ⟨c, rfl⟩ := (kernelEquiv Δ hg z).surjective C
  rw [quotientPoint, Equiv.symm_apply_apply]
  exact target_arrow hg z c

theorem torus_sum (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z) =
      ∑ᶠ C : Lines ℓ (normalizedTorus z), WeilDivisor.ofPoint (quotientPoint Δ hg z C) := by
  have := finite_branch (Δ := Δ) hg
  have := (lines_bound (ℓ := ℓ) z).1
  let := Fintype.ofFinite (Branch N ℓ Δ)
  let := Fintype.ofFinite (Lines ℓ (normalizedTorus z))
  rw [marked_sum hg hs, finsum_eq_sum_of_fintype]
  apply Fintype.sum_equiv (kernelEquiv Δ hg z)
  intro c
  rw [quotientPoint, Equiv.symm_apply_apply]

theorem torus_coefficient (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) (x : X) :
    WeilDivisor.coeff (markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z)) x =
      (Nat.card {C : Lines ℓ (normalizedTorus z) // quotientPoint Δ hg z C = x} : ℤ) := by
  have := (lines_bound (ℓ := ℓ) z).1
  let := Fintype.ofFinite (Lines ℓ (normalizedTorus z))
  rw [torus_sum hg hs, finsum_eq_sum_of_fintype, sum_points_coeff]

end Paper60.Weighted
