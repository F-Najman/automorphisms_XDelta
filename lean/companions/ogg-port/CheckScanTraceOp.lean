import CheckFullNormEigen
import Paper60.CMBridgeWork.DimensionBridge.Result
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint

/-! # The norm operator of the scan in §7 on the full Γ₁ cusp space -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan

open Paper60.OggHecke Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion TauCeti HeckeRing.GL2 ModularFormClass
open scoped ModularForm Classical ComplexConjugate

noncomputable section

variable (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

/-- The inverse diamond followed by the two good Hecke factors. -/
def normOp : Module.End ℂ (S1 N) :=
  diamondOpCusp 2 (primeDiamond hg)⁻¹ * heckeTCuspNat 2 ℓ * heckeTCuspNat 2 ℓ

/-- Each newform contributes one basis vector per degeneracy divisor. -/
def lrBasis : Module.Basis (LRIndex N 2) ℂ (S1 N) :=
  Module.Basis.mk (linearIndependent_lrForm N 2) (by
    rw [← Newform.span_levelRaise_eq_top N 2, Submodule.span_le]
    rintro _ ⟨M, d, hM, hd, h, g, rfl⟩
    exact Submodule.subset_span
      ⟨⟨⟨(⟨M, NeZero.pos M⟩, ⟨d, NeZero.pos d⟩), h⟩, g⟩, rfl⟩)

theorem lrBasis_apply (v : LRIndex N 2) : lrBasis N v = lrForm N 2 v :=
  Module.Basis.mk_apply _ _ v

theorem diamond_lrBasis (d : (ZMod N)ˣ) (v : LRIndex N 2) :
    diamondOpCusp 2 d (lrBasis N v) =
      (v.2.χ (ZMod.unitsMap (dvd_of_mul_left_dvd v.1.property) d) : ℂ) • lrBasis N v := by
  rw [lrBasis_apply]
  exact (mem_cuspFormCharSpace_iff 2 _ _).mp
    (lrForm_mem_actualSpace v (χ := v.2.χ.comp (ZMod.unitsMap (dvd_of_mul_left_dvd v.1.property)))
      rfl) d

theorem normOp_lrBasis (v : LRIndex N 2) :
    normOp N ℓ hg (lrBasis N v) =
      ((‖qCoeff v.2.toCuspForm ℓ‖ ^ 2 : ℝ) : ℂ) • lrBasis N v := by
  have hp := (Fact.out : ℓ.Prime)
  have hc := hp.coprime_iff_not_dvd.mpr hg
  have hv := dvd_of_mul_left_dvd v.1.property
  have hm := hc.coprime_dvd_right hv
  let a := qCoeff v.2.toCuspForm ℓ
  have ha : a = v.2.eigenvalue ⟨ℓ, hp.pos⟩ hm :=
    v.2.qExpansion_coeff_eq_eigenvalue ⟨ℓ, hp.pos⟩ hm
  have he : heckeTCuspNat 2 ℓ (lrBasis N v) = a • lrBasis N v := by
    rw [lrBasis_apply, lrForm, ha]
    exact v.2.heckeTCuspNat_levelRaise_eq_eigenvalue_smul v.1.property hp hc
  have hadj : a * (v.2.χ (ZMod.unitsMap hv (primeDiamond hg)⁻¹) : ℂ) = conj a := by
    rw [ha, map_inv, primeDiamond, ZMod.unitsMap_unitOfCoprime, map_inv]
    conv_lhs =>
      lhs
      rw [v.2.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp hm]
    rw [mul_comm _ (conj _), mul_assoc, Units.mul_inv, mul_one]
  rw [normOp, mul_apply_eq_comp, he, map_smul, mul_apply_eq_comp, he, map_smul,
    diamond_lrBasis, smul_smul, smul_smul, mul_assoc, hadj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem normOp_preserves_actual :
    ∀ x ∈ actualSpace N χ, normOp N ℓ hg x ∈ actualSpace N χ := by
  intro x hx
  apply (mem_cuspFormCharSpace_iff 2 _ _).mpr
  intro d
  have hd : diamondOpCusp 2 d x = (χ d : ℂ) • x :=
    (mem_cuspFormCharSpace_iff 2 _ _).mp hx d
  have hc : Commute (normOp N ℓ hg) (diamondOpCusp 2 d) := by
    have hu : Commute (diamondOpCusp 2 (primeDiamond hg)⁻¹) (diamondOpCusp 2 d) := by
      change LinearMap.comp _ _ = LinearMap.comp _ _
      rw [← diamondOpCusp_mul, ← diamondOpCusp_mul, mul_comm]
    have ht := commute_heckeTCuspNat_diamondOpCusp 2 ℓ d
    exact (hu.mul_left ht).mul_left ht
  change diamondOpCusp 2 d (normOp N ℓ hg x) = _
  rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hd, map_smul]

#print axioms normOp_lrBasis
#print axioms normOp_preserves_actual

end
end Paper60.OggPort.Scan
