import Definitions.Def_AlgebraicCurve_Correspondence
import Definitions.Def_AlgebraicCurve_IsCurveOver

set_option autoImplicit false

/-! Composition of a finite correspondence with curve automorphisms, on the
native divisor classes used in Paper 60. -/

namespace Paper60.OggPort

open AlgebraicCurve
open scoped Pointwise

noncomputable section

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

private theorem restrictAlong_comp_algEquiv (φ : F →ₐ[K] L) (a : F ≃ₐ[K] F)
    (hφ : φ.toRingHom.IsIntegral) (hφa : (φ.comp a.toAlgHom).toRingHom.IsIntegral) (w : Place K L) :
    w.restrictAlong (φ.comp a.toAlgHom) hφa = a⁻¹ • w.restrictAlong φ hφ := by
  apply Place.ext
  ext x
  change φ (a x) ∈ w.toValuationSubring ↔ x ∈ (a⁻¹ • w.restrictAlong φ hφ).toValuationSubring
  rw [Place.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  rfl

private theorem ramificationIndexAlong_comp_algEquiv (φ : F →ₐ[K] L) (a : F ≃ₐ[K] F)
    (hφ : φ.toRingHom.IsIntegral) (hφa : (φ.comp a.toAlgHom).toRingHom.IsIntegral) (w : Place K L) :
    w.ramificationIndexAlong (φ.comp a.toAlgHom) = w.ramificationIndexAlong φ := by
  let v := w.restrictAlong φ hφ
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have h := w.ord_restrictAlong (φ.comp a.toAlgHom) hφa (a.symm (π : F))
  have hs : (w.restrictAlong (φ.comp a.toAlgHom) hφa).ord (a.symm (π : F)) = v.ord (π : F) := by
    rw [restrictAlong_comp_algEquiv φ a hφ hφa]
    exact Place.ord_smul a⁻¹ v (π : F)
  change w.ord (φ (a (a.symm (π : F)))) =
    (w.ramificationIndexAlong (φ.comp a.toAlgHom) : ℤ) *
      (w.restrictAlong (φ.comp a.toAlgHom) hφa).ord (a.symm (π : F)) at h
  rw [a.apply_symm_apply, hs, w.ord_restrictAlong φ hφ, v.ord_coe_irreducible hπ, mul_one, mul_one] at h
  exact_mod_cast h.symm

private theorem inertiaDegAlong_one [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
    (φ : F →ₐ[K] L) (hφ : φ.toRingHom.IsIntegral) (w : Place K L) :
    w.inertiaDegAlong φ hφ = 1 := by
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have h := Place.deg_restrict_mul_inertiaDeg (F := F) w
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
  exact h

private theorem pullbackAlong_comp_algEquiv [HasPrincipalDivisors K L]
    (φ : F →ₐ[K] L) (a : F ≃ₐ[K] F)
    (hφ : φ.toRingHom.IsIntegral) (hφa : (φ.comp a.toAlgHom).toRingHom.IsIntegral)
    (D : Divisor K F) :
    Divisor.pullbackAlong (φ.comp a.toAlgHom) hφa D = Divisor.pullbackAlong φ hφ (a • D) := by
  apply Finsupp.ext
  intro w
  rw [Divisor.pullbackAlong_apply, Divisor.pullbackAlong_apply,
    ramificationIndexAlong_comp_algEquiv φ a hφ hφa,
    restrictAlong_comp_algEquiv φ a hφ hφa, Divisor.smul_apply]

private theorem pushforwardAlong_comp_algEquiv [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
    (ψ : F →ₐ[K] L) (b : F ≃ₐ[K] F)
    (hψ : ψ.toRingHom.IsIntegral) (hψb : (ψ.comp b.toAlgHom).toRingHom.IsIntegral)
    (D : Divisor K L) :
    Divisor.pushforwardAlong (ψ.comp b.toAlgHom) hψb D =
      b⁻¹ • Divisor.pushforwardAlong ψ hψ D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, smul_add, hD, hE]
  | single w n =>
    rw [Divisor.pushforwardAlong_single, Divisor.pushforwardAlong_single, Divisor.smul_single,
      restrictAlong_comp_algEquiv ψ b hψ hψb, inertiaDegAlong_one, inertiaDegAlong_one]

/-- Precomposition of a geometric correspondence acts on divisor classes by
precomposing its first function-field map. -/
theorem nativePicardCorrespondence_precompose
    [HasPrincipalDivisors K L] (φ ψ : F →ₐ[K] L) (a : F ≃ₐ[K] F)
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hφa : (φ.comp a.toAlgHom).toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K φ hφ)
    (hFIa : FundamentalIdentityAlong K (φ.comp a.toAlgHom) hφa)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin)
    (x : Pic0 K F) :
    Pic0.correspondence (φ.comp a.toAlgHom) ψ hφa hψ hFIa hfin hN x =
      Pic0.correspondence φ ψ hφ hψ hFI hfin hN (a • x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.smul_mk, Pic0.correspondence_mk, Pic0.correspondence_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  rw [Pic0.coe_degZeroCorrespondence, Pic0.coe_degZeroCorrespondence,
    Pic0.coe_degZeroSMulHom, Divisor.correspondence_apply, Divisor.correspondence_apply,
    pullbackAlong_comp_algEquiv φ a hφ hφa]

/-- Postcomposition by the place action of an inverse field automorphism
precomposes the second function-field map. -/
theorem nativePicardCorrespondence_postcompose
    [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
    (φ ψ : F →ₐ[K] L) (b : F ≃ₐ[K] F)
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hψb : (ψ.comp b.toAlgHom).toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K φ hφ)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin)
    (hfinb : FiniteAlong K (ψ.comp b.toAlgHom))
    (hNb : NormFormulaAlong K (ψ.comp b.toAlgHom) hfinb)
    (x : Pic0 K F) :
    Pic0.correspondence φ (ψ.comp b.toAlgHom) hφ hψb hFI hfinb hNb x =
      b⁻¹ • Pic0.correspondence φ ψ hφ hψ hFI hfin hN x := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.correspondence_mk, Pic0.correspondence_mk, Pic0.smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  rw [Pic0.coe_degZeroCorrespondence, Pic0.coe_degZeroSMulHom,
    Pic0.coe_degZeroCorrespondence, Divisor.correspondence_apply,
    Divisor.correspondence_apply, pushforwardAlong_comp_algEquiv ψ b hψ hψb]

#print axioms nativePicardCorrespondence_precompose
#print axioms nativePicardCorrespondence_postcompose

end
end Paper60.OggPort
